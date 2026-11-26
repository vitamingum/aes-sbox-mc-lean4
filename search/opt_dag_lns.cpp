// search/opt_dag_lns.cpp
// 16-Core Destroy-and-Repair Linear-DAG LNS + Exact MITM + Depth-Drop + S3 AND-Kick Optimizer
// Starts directly from ANY verified NCFF-0.1-2026 {AND, XOR, XNOR} circuit and monotonically
// crushes total gate count G and/or gate depth GD while preserving A and AD (zero NOT gates).
// Every accepted best circuit is 256/256 FIPS-197 bit-parallel verified.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

#ifdef _MSC_VER
#include <intrin.h>
static inline int popcnt64(uint64_t x) { return (int)__popcnt64(x); }
static inline int ctz64(uint64_t x) {
    unsigned long idx;
    _BitScanForward64(&idx, x);
    return (int)idx;
}
#else
static inline int popcnt64(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz64(uint64_t x) { return __builtin_ctzll(x); }
#endif

// ============================================================================
// FIPS-197 AES S-box
// ============================================================================
static uint8_t SBOX[256];
static uint8_t TARGET_LUT[256];
static bool IS_INV_MODE = false;
static std::string IN_PREF = "U", OUT_PREF = "S";

static uint8_t gf_mul(uint8_t a, uint8_t b) {
    uint8_t r = 0;
    for (int i = 0; i < 8; ++i) {
        if (b & 1) r ^= a;
        uint8_t hi = a & 0x80;
        a = (uint8_t)(a << 1);
        if (hi) a ^= 0x1B;
        b >>= 1;
    }
    return r;
}

static uint8_t gf_inv(uint8_t x) {
    if (x == 0) return 0;
    uint8_t r = 1, base = x;
    int e = 254;
    while (e) {
        if (e & 1) r = gf_mul(r, base);
        base = gf_mul(base, base);
        e >>= 1;
    }
    return r;
}

static void init_aes(bool inv_mode) {
    IS_INV_MODE = inv_mode;
    for (int x = 0; x < 256; ++x) {
        uint8_t inv = gf_inv((uint8_t)x);
        uint8_t y = inv;
        for (int s = 1; s <= 4; ++s) y ^= (uint8_t)((inv << s) | (inv >> (8 - s)));
        SBOX[x] = (uint8_t)(y ^ 0x63);
    }
    if (inv_mode) {
        for (int x = 0; x < 256; ++x) TARGET_LUT[SBOX[x]] = (uint8_t)x;
    } else {
        for (int x = 0; x < 256; ++x) TARGET_LUT[x] = SBOX[x];
    }
}

// ============================================================================
// Exact SLP / DAG Representation
// ============================================================================
enum GateOp : uint8_t { OP_XOR = 0, OP_XNOR = 1, OP_AND = 2 };

struct Gate {
    GateOp op;
    int in1, in2;
};

struct DagCircuit {
    std::vector<Gate> gates; // wire index = 8 + i
    int out_wire[8] = {};
    bool msb_first = true;
    int A = 0, AD = 0, G = 0, GD = 0, XX = 0, nXOR = 0, nXNOR = 0;
};

struct DagMeta {
    int N = 0;
    int A = 0;
    std::vector<int> and_id;    // -1 if not AND, else 0..A-1
    std::vector<uint64_t> mask; // linear combo of {U0..U7, a_0..a_{A-1}}
    std::vector<uint8_t> pol;   // constant parity
    std::vector<int> depth;
    std::vector<int> adepth;
    std::vector<int> fanout;
    std::vector<int> need_by;   // latest depth allowed to meet max_gd
    std::vector<int> out_idx;   // -1 or 0..7
    std::vector<bool> feeds_and;
    int GD = 0, AD = 0;
};

static void analyze_dag(const DagCircuit& c, int max_gd, DagMeta& m) {
    int ng = (int)c.gates.size();
    m.N = 8 + ng;
    m.and_id.assign(m.N, -1);
    m.mask.assign(m.N, 0);
    m.pol.assign(m.N, 0);
    m.depth.assign(m.N, 0);
    m.adepth.assign(m.N, 0);
    m.fanout.assign(m.N, 0);
    m.need_by.assign(m.N, max_gd);
    m.out_idx.assign(m.N, -1);
    m.feeds_and.assign(m.N, false);

    for (int i = 0; i < 8; ++i) {
        m.mask[i] = 1ULL << i;
        m.pol[i] = 0;
    }
    int ac = 0;
    for (int i = 0; i < ng; ++i) {
        const auto& g = c.gates[i];
        int w = 8 + i;
        m.fanout[g.in1]++;
        m.fanout[g.in2]++;
        m.depth[w] = std::max(m.depth[g.in1], m.depth[g.in2]) + 1;
        m.adepth[w] = std::max(m.adepth[g.in1], m.adepth[g.in2]) + (g.op == OP_AND ? 1 : 0);
        if (g.op == OP_AND) {
            m.and_id[w] = ac;
            m.mask[w] = 1ULL << (8 + ac);
            m.pol[w] = 0;
            m.feeds_and[g.in1] = true;
            m.feeds_and[g.in2] = true;
            ++ac;
        } else if (g.op == OP_XOR) {
            m.mask[w] = m.mask[g.in1] ^ m.mask[g.in2];
            m.pol[w] = m.pol[g.in1] ^ m.pol[g.in2];
        } else {
            m.mask[w] = m.mask[g.in1] ^ m.mask[g.in2];
            m.pol[w] = m.pol[g.in1] ^ m.pol[g.in2] ^ 1;
        }
    }
    m.A = ac;
    m.GD = 0; m.AD = 0;
    for (int o = 0; o < 8; ++o) {
        int w = c.out_wire[o];
        m.out_idx[w] = o;
        m.GD = std::max(m.GD, m.depth[w]);
        m.AD = std::max(m.AD, m.adepth[w]);
        m.need_by[w] = std::min(m.need_by[w], max_gd);
    }
    for (int i = ng - 1; i >= 0; --i) {
        int w = 8 + i;
        const auto& g = c.gates[i];
        int nb = m.need_by[w] - 1;
        m.need_by[g.in1] = std::min(m.need_by[g.in1], nb);
        m.need_by[g.in2] = std::min(m.need_by[g.in2], nb);
    }
}

static bool verify_dag(DagCircuit& c) {
    int ng = (int)c.gates.size();
    int N = 8 + ng;
    std::vector<int> d(N, 0), ad(N, 0);
    int nA = 0, nX = 0, nXN = 0;
    for (int i = 0; i < ng; ++i) {
        const auto& g = c.gates[i];
        int w = 8 + i;
        if (g.in1 < 0 || g.in1 >= w || g.in2 < 0 || g.in2 >= w) return false;
        d[w] = std::max(d[g.in1], d[g.in2]) + 1;
        ad[w] = std::max(ad[g.in1], ad[g.in2]) + (g.op == OP_AND ? 1 : 0);
        if (g.op == OP_AND) ++nA;
        else if (g.op == OP_XOR) ++nX;
        else ++nXN;
    }
    int gd = 0, mad = 0;
    for (int o = 0; o < 8; ++o) {
        if (c.out_wire[o] < 0 || c.out_wire[o] >= N) return false;
        gd = std::max(gd, d[c.out_wire[o]]);
        mad = std::max(mad, ad[c.out_wire[o]]);
    }
    std::vector<uint64_t> t0(N), t1(N), t2(N), t3(N);
    for (int i = 0; i < 8; ++i) {
        int sh = c.msb_first ? (7 - i) : i;
        uint64_t v[4] = {};
        for (int x = 0; x < 256; ++x) if ((x >> sh) & 1) v[x >> 6] |= (1ULL << (x & 63));
        t0[i] = v[0]; t1[i] = v[1]; t2[i] = v[2]; t3[i] = v[3];
    }
    for (int i = 0; i < ng; ++i) {
        const auto& g = c.gates[i];
        int w = 8 + i, a = g.in1, b = g.in2;
        if (g.op == OP_XOR) {
            t0[w] = t0[a] ^ t0[b]; t1[w] = t1[a] ^ t1[b];
            t2[w] = t2[a] ^ t2[b]; t3[w] = t3[a] ^ t3[b];
        } else if (g.op == OP_XNOR) {
            t0[w] = ~(t0[a] ^ t0[b]); t1[w] = ~(t1[a] ^ t1[b]);
            t2[w] = ~(t2[a] ^ t2[b]); t3[w] = ~(t3[a] ^ t3[b]);
        } else {
            t0[w] = t0[a] & t0[b]; t1[w] = t1[a] & t1[b];
            t2[w] = t2[a] & t2[b]; t3[w] = t3[a] & t3[b];
        }
    }
    for (int x = 0; x < 256; ++x) {
        uint8_t y = 0;
        int blk = x >> 6, bit = x & 63;
        for (int i = 0; i < 8; ++i) {
            int w = c.out_wire[i];
            uint64_t wd = (blk == 0 ? t0[w] : blk == 1 ? t1[w] : blk == 2 ? t2[w] : t3[w]);
            if ((wd >> bit) & 1ULL) y |= (uint8_t)(1 << (c.msb_first ? (7 - i) : i));
        }
        if (y != TARGET_LUT[x]) return false;
    }
    c.A = nA; c.AD = mad; c.G = ng; c.GD = gd; c.XX = nX + nXN; c.nXOR = nX; c.nXNOR = nXN;
    return true;
}

static bool load_ncff(const std::string& path, DagCircuit& c) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line;
    bool in_slp = false;
    IN_PREF = "U"; OUT_PREF = "S";
    std::vector<std::string> slp_lines;
    while (std::getline(in, line)) {
        auto s = line.find_first_not_of(" \t\r\n");
        if (s == std::string::npos) continue;
        line = line.substr(s);
        while (!line.empty() && (line.back() == ' ' || line.back() == '\t' || line.back() == '\r' || line.back() == '\n'))
            line.pop_back();
        if (!in_slp) {
            if (line.rfind("Inputs:", 0) == 0) {
                std::istringstream iss(line.substr(7));
                std::string tok;
                if (iss >> tok) {
                    auto col = tok.find(':');
                    if (col != std::string::npos) tok = tok.substr(0, col);
                    while (!tok.empty() && std::isdigit((unsigned char)tok.back())) tok.pop_back();
                    if (!tok.empty()) IN_PREF = tok;
                }
            } else if (line.rfind("Outputs:", 0) == 0) {
                std::istringstream iss(line.substr(8));
                std::string tok;
                if (iss >> tok) {
                    auto col = tok.find(':');
                    if (col != std::string::npos) tok = tok.substr(0, col);
                    while (!tok.empty() && std::isdigit((unsigned char)tok.back())) tok.pop_back();
                    if (!tok.empty()) OUT_PREF = tok;
                }
            } else if (line == "begin SLP") {
                in_slp = true;
            }
            continue;
        }
        if (line == "end SLP") break;
        if (line[0] == '%' || line[0] == '#') continue;
        slp_lines.push_back(line);
    }
    std::unordered_map<std::string, int> wmap;
    for (int i = 0; i < 8; ++i) wmap[IN_PREF + std::to_string(i)] = i;
    c.gates.clear();
    for (const auto& sl : slp_lines) {
        std::istringstream iss(sl);
        std::string op, out, a, b;
        if (!(iss >> op >> out >> a >> b)) continue;
        GateOp gop;
        if (op == "XOR") gop = OP_XOR;
        else if (op == "XNOR") gop = OP_XNOR;
        else if (op == "AND") gop = OP_AND;
        else continue;
        int w = 8 + (int)c.gates.size();
        c.gates.push_back({gop, wmap[a], wmap[b]});
        wmap[out] = w;
    }
    for (int o = 0; o < 8; ++o) c.out_wire[o] = wmap[OUT_PREF + std::to_string(o)];
    c.msb_first = true;
    if (verify_dag(c)) return true;
    c.msb_first = false;
    return verify_dag(c);
}

static void export_ncff(const DagCircuit& c, const std::string& out_path, const std::string& cname) {
    int N = 8 + (int)c.gates.size();
    std::vector<std::string> names(N);
    for (int i = 0; i < 8; ++i) names[i] = IN_PREF + std::to_string(i);
    std::vector<int> is_out(N, -1);
    for (int o = 0; o < 8; ++o) is_out[c.out_wire[o]] = o;
    int a_cnt = 0, t_cnt = 0;
    for (int i = 0; i < (int)c.gates.size(); ++i) {
        int w = 8 + i;
        if (is_out[w] >= 0) names[w] = OUT_PREF + std::to_string(is_out[w]);
        else if (c.gates[i].op == OP_AND) names[w] = "a" + std::to_string(++a_cnt);
        else names[w] = "t" + std::to_string(++t_cnt);
    }
    std::ofstream out(out_path);
    out << "%NCFF-0.1-2026 (NIST Circuit File Format)\n\n";
    out << "## Circuit\n";
    out << "begin circuit " << cname << "\n\n";
    out << "  % Description: AES " << (IS_INV_MODE ? "InvSbox" : "Sbox Forward") << ", compatible with NIST-FIPS 197\n";
    out << "  % Tally of gates (" << c.G << "): " << c.A << " AND; " << c.nXOR << " XOR; " << c.nXNOR << " XNOR\n";
    out << "  % Gate depth " << c.GD << "; AND depth " << c.AD << "\n\n";
    out << "Inputs: " << IN_PREF << "0:" << IN_PREF << "7\n";
    out << "Outputs: " << OUT_PREF << "0:" << OUT_PREF << "7\n";
    out << "Internal: a1:a" << a_cnt << " t1:t" << t_cnt << "\n";
    out << "GateSyntax: GateName Output Inputs\n\n";
    out << "begin SLP\n";
    for (int i = 0; i < (int)c.gates.size(); ++i) {
        const auto& g = c.gates[i];
        const char* op = (g.op == OP_AND ? "AND" : g.op == OP_XOR ? "XOR" : "XNOR");
        out << op << " " << names[8 + i] << " " << names[g.in1] << " " << names[g.in2] << "\n";
    }
    out << "end SLP\n";
    out << "end circuit\n";
}

// ============================================================================
// Dead-Gate Removal + Topological Compaction + Exact 1-Gate Peepholes
// ============================================================================
static void compact_dead(DagCircuit& c) {
    int ng = (int)c.gates.size();
    int N = 8 + ng;
    std::vector<bool> live(N, false);
    for (int i = 0; i < 8; ++i) live[i] = true;
    for (int o = 0; o < 8; ++o) live[c.out_wire[o]] = true;
    for (int i = ng - 1; i >= 0; --i) {
        int w = 8 + i;
        if (live[w]) {
            live[c.gates[i].in1] = true;
            live[c.gates[i].in2] = true;
        }
    }
    std::vector<int> remap(N, -1);
    for (int i = 0; i < 8; ++i) remap[i] = i;
    std::vector<Gate> ngates;
    ngates.reserve(ng);
    for (int i = 0; i < ng; ++i) {
        int w = 8 + i;
        if (!live[w]) continue;
        remap[w] = 8 + (int)ngates.size();
        ngates.push_back({c.gates[i].op, remap[c.gates[i].in1], remap[c.gates[i].in2]});
    }
    c.gates.swap(ngates);
    for (int o = 0; o < 8; ++o) c.out_wire[o] = remap[c.out_wire[o]];
}

static void peephole_cleanup(DagCircuit& c, int max_gd) {
    compact_dead(c);
    bool changed = true;
    int passes = 0;
    while (changed && ++passes <= 20) {
        changed = false;
        DagMeta m;
        analyze_dag(c, max_gd, m);
        int ng = (int)c.gates.size();

        // 1. Duplicate linear wire elimination (same mask, same or absorbable polarity!)
        for (int i = 0; i < ng && !changed; ++i) {
            if (c.gates[i].op == OP_AND) continue;
            int w = 8 + i;
            for (int e = 0; e < w; ++e) {
                if (m.mask[e] != m.mask[w]) continue;
                if (m.depth[e] > m.need_by[w]) continue;
                if (m.pol[e] == m.pol[w]) {
                    // Exact match! Redirect all consumers of w to e!
                    for (int j = i + 1; j < ng; ++j) {
                        if (c.gates[j].in1 == w) c.gates[j].in1 = e;
                        if (c.gates[j].in2 == w) c.gates[j].in2 = e;
                    }
                    for (int o = 0; o < 8; ++o) if (c.out_wire[o] == w) c.out_wire[o] = e;
                    compact_dead(c);
                    changed = true;
                    break;
                } else if (!m.feeds_and[w] && m.out_idx[w] < 0) {
                    // Opposite polarity, ONLY feeds linear gates -> flip their XOR<->XNOR!
                    for (int j = i + 1; j < ng; ++j) {
                        bool f1 = (c.gates[j].in1 == w);
                        bool f2 = (c.gates[j].in2 == w);
                        if (f1) c.gates[j].in1 = e;
                        if (f2) c.gates[j].in2 = e;
                        if (f1 ^ f2) c.gates[j].op = (c.gates[j].op == OP_XOR) ? OP_XNOR : OP_XOR;
                    }
                    compact_dead(c);
                    changed = true;
                    break;
                }
            }
        }
        if (changed) continue;

        // 2. Fanout-1 child pair-shortcut: if w = op(u, v) where u (or v) is a fanout-1 linear gate,
        //    and there exist two earlier wires p, q != u with mask[p]^mask[q] == mask[w] and depth <= need_by[w]!
        for (int i = 0; i < ng && !changed; ++i) {
            if (c.gates[i].op == OP_AND) continue;
            int w = 8 + i;
            int u = c.gates[i].in1, v = c.gates[i].in2;
            bool u_f1 = (u >= 8 && c.gates[u - 8].op != OP_AND && m.fanout[u] == 1 && m.out_idx[u] < 0);
            bool v_f1 = (v >= 8 && c.gates[v - 8].op != OP_AND && m.fanout[v] == 1 && m.out_idx[v] < 0);
            if (!u_f1 && !v_f1) continue;
            int kill_w = u_f1 ? u : v;
            int maxd_in = m.need_by[w] - 1;
            // Search p < q < w (skipping kill_w) for mask[p]^mask[q] == mask[w]
            for (int p = 0; p < w && !changed; ++p) {
                if (p == kill_w || m.depth[p] > maxd_in) continue;
                uint64_t need = m.mask[w] ^ m.mask[p];
                for (int q = p + 1; q < w; ++q) {
                    if (q == kill_w || m.depth[q] > maxd_in) continue;
                    if (m.mask[q] == need) {
                        uint8_t bp = m.pol[p] ^ m.pol[q];
                        c.gates[i].in1 = p;
                        c.gates[i].in2 = q;
                        c.gates[i].op = (bp == m.pol[w]) ? OP_XOR : OP_XNOR;
                        compact_dead(c);
                        changed = true;
                        break;
                    }
                }
            }
        }
    }
}

// ============================================================================
// Fast Pair Hash Table & Huffman Depth
// ============================================================================
struct FastPairHT {
    static constexpr int CAP = 131072;
    static constexpr int MASK = CAP - 1;
    uint64_t keys[CAP];
    int vals[CAP];
    int depths[CAP];
    int count = 0;

    void clear() { std::memset(keys, 0, sizeof(keys)); count = 0; }
    static inline uint32_t h64(uint64_t x) {
        x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33;
        return (uint32_t)x & MASK;
    }
    inline void insert_min_depth(uint64_t k, int val, int d) {
        if (count >= (CAP * 3) / 4) return;
        uint32_t idx = h64(k);
        while (keys[idx] != 0) {
            if (keys[idx] == k) {
                if (d < depths[idx]) { vals[idx] = val; depths[idx] = d; }
                return;
            }
            idx = (idx + 1) & MASK;
        }
        keys[idx] = k; vals[idx] = val; depths[idx] = d; ++count;
    }
    inline int find(uint64_t k) const {
        uint32_t idx = h64(k);
        while (keys[idx] != 0) {
            if (keys[idx] == k) return (int)idx;
            idx = (idx + 1) & MASK;
        }
        return -1;
    }
};

static int huffman_depth(const int* ds, int n) {
    if (n <= 0) return 0;
    if (n == 1) return ds[0];
    int buf[64];
    for (int i = 0; i < n; ++i) buf[i] = ds[i];
    int len = n;
    while (len > 1) {
        int i1 = 0, i2 = 1;
        if (buf[i2] < buf[i1]) std::swap(i1, i2);
        for (int i = 2; i < len; ++i) {
            if (buf[i] < buf[i1]) { i2 = i1; i1 = i; }
            else if (buf[i] < buf[i2]) { i2 = i; }
        }
        int nd = std::max(buf[i1], buf[i2]) + 1;
        int hi = std::max(i1, i2), lo = std::min(i1, i2);
        buf[lo] = nd;
        buf[hi] = buf[len - 1];
        --len;
    }
    return buf[0];
}

// ============================================================================
// Convex-Window Destroy-and-Repair LNS Move!
// ============================================================================
struct WindowTarget {
    int orig_wire;
    uint64_t mask;
    uint8_t pol;
    int deadline;
    bool strict_pol; // true if output S_o or feeds AND gate in POST
};

static bool try_window_lns(DagCircuit& c, int max_gd, std::mt19937_64& rng,
                           int max_delta_accept, int* out_delta = nullptr) {
    DagMeta m;
    analyze_dag(c, max_gd, m);
    int ng = (int)c.gates.size();
    int N = m.N;

    // Collect indices of all linear gates
    std::vector<int> lin_wires;
    lin_wires.reserve(ng);
    for (int i = 0; i < ng; ++i) if (c.gates[i].op != OP_AND) lin_wires.push_back(8 + i);
    if (lin_wires.size() < 2) return false;

    // Choose a seed set D of linear gates using one of 4 strategies!
    std::vector<bool> inD(N, false);
    int strat = (int)(rng() % 4);
    if (strat == 0) {
        // Strategy 0: Backward linear cone from 1..4 random linear gates (stops at AND/U)
        int n_seeds = 1 + (int)(rng() % 3);
        int target_K = 2 + (int)(rng() % 14);
        std::vector<int> q;
        for (int s = 0; s < n_seeds; ++s) {
            int w = lin_wires[rng() % lin_wires.size()];
            if (!inD[w]) { inD[w] = true; q.push_back(w); }
        }
        int head = 0, cnt = (int)q.size();
        while (head < (int)q.size() && cnt < target_K) {
            int w = q[head++];
            const auto& g = c.gates[w - 8];
            int ch[2] = {g.in1, g.in2};
            if (rng() & 1) std::swap(ch[0], ch[1]);
            for (int u : ch) {
                if (cnt >= target_K) break;
                if (u >= 8 && c.gates[u - 8].op != OP_AND && !inD[u]) {
                    if (m.fanout[u] == 1 || (rng() % 3) != 0) {
                        inD[u] = true; q.push_back(u); ++cnt;
                    }
                }
            }
        }
    } else if (strat == 1) {
        // Strategy 1: Contiguous topological slice of K linear gates (same AND-depth band!)
        int pos = (int)(rng() % lin_wires.size());
        int ad_band = m.adepth[lin_wires[pos]];
        int target_K = 3 + (int)(rng() % 18);
        int cnt = 0;
        for (int p = pos; p < (int)lin_wires.size() && cnt < target_K; ++p) {
            int w = lin_wires[p];
            if (m.adepth[w] == ad_band) { inD[w] = true; ++cnt; }
        }
    } else if (strat == 2) {
        // Strategy 2: All linear gates in one entire AND-depth band (or subset of it!)
        int ad_band = m.adepth[lin_wires[rng() % lin_wires.size()]];
        for (int w : lin_wires) if (m.adepth[w] == ad_band && (rng() % 10) < 8) inD[w] = true;
    } else {
        // Strategy 3: Critical-path / output-cone cluster (helps drop GD and outputs!)
        int n_seeds = 1 + (int)(rng() % 4);
        int target_K = 3 + (int)(rng() % 16);
        std::vector<int> q;
        for (int s = 0; s < n_seeds; ++s) {
            int o = (int)(rng() % 8);
            int w = c.out_wire[o];
            if (w >= 8 && c.gates[w - 8].op != OP_AND && !inD[w]) { inD[w] = true; q.push_back(w); }
        }
        int head = 0, cnt = (int)q.size();
        while (head < (int)q.size() && cnt < target_K) {
            int w = q[head++];
            const auto& g = c.gates[w - 8];
            for (int u : {g.in1, g.in2}) {
                if (cnt >= target_K) break;
                if (u >= 8 && c.gates[u - 8].op != OP_AND && !inD[u]) {
                    inD[u] = true; q.push_back(u); ++cnt;
                }
            }
        }
    }

    // Enforce convexity of D (pure linear gates, NO path D -> surviving -> D)!
    for (int iter = 0; iter < 4; ++iter) {
        std::vector<bool> fromD(N, false), toD(N, false);
        for (int i = 0; i < ng; ++i) {
            int w = 8 + i;
            if (inD[w]) fromD[w] = true;
            else if (fromD[c.gates[i].in1] || fromD[c.gates[i].in2]) fromD[w] = true;
        }
        for (int i = ng - 1; i >= 0; --i) {
            int w = 8 + i;
            if (inD[w]) toD[w] = true;
            if (toD[w]) {
                toD[c.gates[i].in1] = true;
                toD[c.gates[i].in2] = true;
            }
        }
        bool clean = true;
        for (int i = 0; i < ng; ++i) {
            int w = 8 + i;
            if (!inD[w] && fromD[w] && toD[w]) {
                if (c.gates[i].op != OP_AND) {
                    inD[w] = true;
                    clean = false;
                } else {
                    // AND gate sandwiched inside D -> drop all D gates after this AND gate!
                    for (int j = i + 1; j < ng; ++j) if (inD[8 + j] && fromD[8 + j]) inD[8 + j] = false;
                    clean = false;
                    break;
                }
            }
        }
        if (clean) break;
    }

    // Recompute exact PRE / D / POST partition
    std::vector<bool> fromD(N, false);
    int K = 0;
    for (int i = 0; i < ng; ++i) {
        int w = 8 + i;
        if (inD[w]) { fromD[w] = true; ++K; }
        else if (fromD[c.gates[i].in1] || fromD[c.gates[i].in2]) fromD[w] = true;
    }
    if (K < 2 || K > 65) return false;
    // Double-check convexity: no wire in D may read a wire in POST (!inD && fromD)
    for (int i = 0; i < ng; ++i) {
        int w = 8 + i;
        if (inD[w]) {
            int a = c.gates[i].in1, b = c.gates[i].in2;
            if ((!inD[a] && fromD[a]) || (!inD[b] && fromD[b])) return false;
        }
    }

    // Identify PRE wires and exit targets E (wires in D consumed by POST or outputs!)
    std::vector<int> pre_wires;
    pre_wires.reserve(N);
    for (int w = 0; w < N; ++w) if (!fromD[w]) pre_wires.push_back(w);

    std::vector<bool> is_exit(N, false);
    std::vector<bool> exit_strict_pol(N, false);
    for (int o = 0; o < 8; ++o) {
        int w = c.out_wire[o];
        if (inD[w]) { is_exit[w] = true; exit_strict_pol[w] = true; }
    }
    for (int i = 0; i < ng; ++i) {
        int w = 8 + i;
        if (!inD[w] && fromD[w]) { // POST gate
            const auto& g = c.gates[i];
            if (inD[g.in1]) { is_exit[g.in1] = true; if (g.op == OP_AND) exit_strict_pol[g.in1] = true; }
            if (inD[g.in2]) { is_exit[g.in2] = true; if (g.op == OP_AND) exit_strict_pol[g.in2] = true; }
        }
    }

    std::vector<WindowTarget> E;
    for (int w = 8; w < N; ++w) {
        if (is_exit[w]) {
            E.push_back({w, m.mask[w], m.pol[w], m.need_by[w], exit_strict_pol[w]});
        }
    }
    if (E.empty()) return false;

    // Build Basis B from PRE wires!
    struct BWire {
        uint64_t mask;
        uint8_t pol;
        int depth;
        int orig_w; // >= 0 if in PRE, -1 if newly synthesized
        int p1, p2; // indices in B if newly synthesized
    };
    std::vector<BWire> B;
    B.reserve(pre_wires.size() + K + 4);
    std::unordered_map<uint64_t, int> in_B;
    in_B.reserve(512);
    thread_local FastPairHT pair_ht;
    pair_ht.clear();

    // Map raw bit b (0..63) -> index in B (if present in PRE!)
    int raw_to_b[64];
    std::fill(raw_to_b, raw_to_b + 64, -1);

    auto add_B = [&](const BWire& bw) -> int {
        int idx = (int)B.size();
        B.push_back(bw);
        if (bw.orig_w >= 0 && popcnt64(bw.mask) == 1 && bw.pol == 0) {
            raw_to_b[ctz64(bw.mask)] = idx;
        }
        auto it = in_B.find(bw.mask);
        if (it == in_B.end() || bw.depth < B[it->second].depth) {
            in_B[bw.mask] = idx;
        }
        for (int i = 0; i < idx; ++i) {
            uint64_t pm = B[i].mask ^ bw.mask;
            if (pm == 0) continue;
            int pd = std::max(B[i].depth, bw.depth) + 1;
            if (pd <= max_gd) pair_ht.insert_min_depth(pm, (i << 12) | idx, pd);
        }
        return idx;
    };

    for (int w : pre_wires) {
        add_B({m.mask[w], m.pol[w], m.depth[w], w, -1, -1});
    }
    int n_pre_B = (int)B.size();

    // Exact synthesis budget: allow <= K + max_delta_accept
    int gate_limit = K + max_delta_accept;
    if (gate_limit < 0) return false;

    // Fast Exact Single-Exit & 2-Exit Shared-Wire MITM Solver!
    std::vector<int> solved_bidx(E.size(), -1);
    bool fast_solved = false;

    if (E.size() == 1) {
        const auto& t = E[0];
        // 0 gates?
        auto it0 = in_B.find(t.mask);
        if (it0 != in_B.end() && B[it0->second].depth <= t.deadline) {
            if (!t.strict_pol || B[it0->second].pol == t.pol) {
                solved_bidx[0] = it0->second;
                fast_solved = true;
            }
        }
        // 1 gate?
        if (!fast_solved && gate_limit >= 1) {
            int pi = pair_ht.find(t.mask);
            if (pi >= 0 && pair_ht.depths[pi] <= t.deadline) {
                int a = pair_ht.vals[pi] >> 12, b = pair_ht.vals[pi] & 0xFFF;
                solved_bidx[0] = add_B({t.mask, t.pol, pair_ht.depths[pi], -1, a, b});
                fast_solved = true;
            }
        }
        // 2 gates? ∃ u in B: (t.mask ^ B[u]) in pair_ht with depth <= deadline!
        if (!fast_solved && gate_limit >= 2) {
            int best_d = 999, bu = -1, ba = -1, bb = -1;
            for (int u = 0; u < n_pre_B; ++u) {
                if (B[u].depth >= t.deadline) continue;
                int pi = pair_ht.find(t.mask ^ B[u].mask);
                if (pi >= 0) {
                    int a = pair_ht.vals[pi] >> 12, b = pair_ht.vals[pi] & 0xFFF;
                    int d1 = pair_ht.depths[pi];
                    int d2 = std::max(d1, B[u].depth) + 1;
                    if (d2 <= t.deadline && d2 < best_d) {
                        best_d = d2; bu = u; ba = a; bb = b;
                    }
                }
            }
            if (bu >= 0) {
                int w1 = add_B({B[ba].mask ^ B[bb].mask, 0, std::max(B[ba].depth, B[bb].depth) + 1, -1, ba, bb});
                solved_bidx[0] = add_B({t.mask, t.pol, best_d, -1, w1, bu});
                fast_solved = true;
            }
        }
    } else if (E.size() == 2 && gate_limit >= 2 && gate_limit <= 3) {
        // Exact 2-exit 2-gate or 3-gate shared-wire MITM!
        const auto& e0 = E[0];
        const auto& e1 = E[1];
        uint64_t diff = e0.mask ^ e1.mask;
        // Case A (2 gates): e0 in pair_ht and diff in B -> e1 = e0 ^ diff (or symmetric)
        auto itd = in_B.find(diff);
        if (itd != in_B.end()) {
            int u = itd->second;
            int p0 = pair_ht.find(e0.mask);
            if (p0 >= 0 && pair_ht.depths[p0] <= e0.deadline &&
                std::max(pair_ht.depths[p0], B[u].depth) + 1 <= e1.deadline) {
                int a = pair_ht.vals[p0] >> 12, b = pair_ht.vals[p0] & 0xFFF;
                int w0 = add_B({e0.mask, e0.pol, pair_ht.depths[p0], -1, a, b});
                int w1 = add_B({e1.mask, e1.pol, std::max(B[w0].depth, B[u].depth) + 1, -1, w0, u});
                solved_bidx[0] = w0; solved_bidx[1] = w1;
                fast_solved = true;
            } else {
                int p1 = pair_ht.find(e1.mask);
                if (p1 >= 0 && pair_ht.depths[p1] <= e1.deadline &&
                    std::max(pair_ht.depths[p1], B[u].depth) + 1 <= e0.deadline) {
                    int a = pair_ht.vals[p1] >> 12, b = pair_ht.vals[p1] & 0xFFF;
                    int w1 = add_B({e1.mask, e1.pol, pair_ht.depths[p1], -1, a, b});
                    int w0 = add_B({e0.mask, e0.pol, std::max(B[w1].depth, B[u].depth) + 1, -1, w1, u});
                    solved_bidx[0] = w0; solved_bidx[1] = w1;
                    fast_solved = true;
                }
            }
        }
        // Case B (3 gates, shared wire w = a^b): e0 = w^c, e1 = w^d -> loop c in B!
        if (!fast_solved && gate_limit >= 3) {
            int max_w_dl = std::min(e0.deadline, e1.deadline) - 1;
            for (int c_idx = 0; c_idx < n_pre_B; ++c_idx) {
                if (B[c_idx].depth >= e0.deadline) continue;
                uint64_t wm = e0.mask ^ B[c_idx].mask;
                int pw = pair_ht.find(wm);
                if (pw < 0 || pair_ht.depths[pw] > max_w_dl) continue;
                auto it_d = in_B.find(e1.mask ^ wm);
                if (it_d == in_B.end()) continue;
                int d_idx = it_d->second;
                if (B[d_idx].depth >= e1.deadline) continue;
                int a = pair_ht.vals[pw] >> 12, b = pair_ht.vals[pw] & 0xFFF;
                int dw = pair_ht.depths[pw];
                int w = add_B({wm, 0, dw, -1, a, b});
                solved_bidx[0] = add_B({e0.mask, e0.pol, std::max(dw, B[c_idx].depth) + 1, -1, w, c_idx});
                solved_bidx[1] = add_B({e1.mask, e1.pol, std::max(dw, B[d_idx].depth) + 1, -1, w, d_idx});
                fast_solved = true;
                break;
            }
        }
    }

    if (!fast_solved) {
        // General Depth-Bounded RNBP + Greedy-Cover BP-XOR on E from PRE!
        struct STarget {
            uint64_t mask;
            int deadline;
            bool solved;
            int solved_bi;
            int rep[48];
            int rep_len;
            int dist;
        };
        std::vector<STarget> st(E.size());

        auto greedy_init = [&](STarget& t) -> bool {
            // Check 0-gate
            auto it = in_B.find(t.mask);
            if (it != in_B.end() && B[it->second].depth <= t.deadline) {
                t.solved = true; t.solved_bi = it->second; t.dist = 0; t.rep[0] = it->second; t.rep_len = 1;
                return true;
            }
            // Check 1-gate
            int pi = pair_ht.find(t.mask);
            if (pi >= 0 && pair_ht.depths[pi] <= t.deadline) {
                t.solved = false; t.dist = 1;
                t.rep[0] = pair_ht.vals[pi] >> 12; t.rep[1] = pair_ht.vals[pi] & 0xFFF;
                t.rep_len = 2;
                return true;
            }
            // Check 2-gate
            for (int u = 0; u < (int)B.size(); ++u) {
                if (B[u].depth >= t.deadline) continue;
                int p2 = pair_ht.find(t.mask ^ B[u].mask);
                if (p2 >= 0) {
                    int a = pair_ht.vals[p2] >> 12, b = pair_ht.vals[p2] & 0xFFF;
                    int ds[3] = {B[u].depth, B[a].depth, B[b].depth};
                    if (huffman_depth(ds, 3) <= t.deadline) {
                        t.solved = false; t.dist = 2;
                        t.rep[0] = u; t.rep[1] = a; t.rep[2] = b; t.rep_len = 3;
                        return true;
                    }
                }
            }
            // Arbitrary-weight greedy cover from PRE + raw bits
            uint64_t rem = t.mask;
            int tmp[48], tl = 0, ds[48];
            while (rem && tl < 42) {
                int rp = popcnt64(rem);
                if (rp <= 1) break;
                auto it2 = in_B.find(rem);
                if (it2 != in_B.end() && B[it2->second].depth <= t.deadline - (tl > 0 ? 1 : 0)) {
                    tmp[tl] = it2->second; ds[tl] = B[it2->second].depth; ++tl; rem = 0; break;
                }
                int p2 = pair_ht.find(rem);
                if (p2 >= 0 && pair_ht.depths[p2] <= t.deadline) {
                    int a = pair_ht.vals[p2] >> 12, b = pair_ht.vals[p2] & 0xFFF;
                    tmp[tl] = a; ds[tl] = B[a].depth; ++tl;
                    tmp[tl] = b; ds[tl] = B[b].depth; ++tl;
                    rem = 0; break;
                }
                int best_b = -1, best_drop = 1, best_d = 999;
                for (int b = 0; b < (int)B.size(); ++b) {
                    if (B[b].depth > t.deadline - 1) continue;
                    int drop = rp - popcnt64(rem ^ B[b].mask);
                    if (drop > best_drop || (drop == best_drop && drop >= 2 && B[b].depth < best_d)) {
                        best_drop = drop; best_b = b; best_d = B[b].depth;
                    }
                }
                if (best_b < 0) break;
                tmp[tl] = best_b; ds[tl] = B[best_b].depth; ++tl;
                rem ^= B[best_b].mask;
            }
            while (rem && tl < 46) {
                int bit = ctz64(rem); rem &= (rem - 1);
                if (raw_to_b[bit] < 0) return false;
                int bi = raw_to_b[bit];
                tmp[tl] = bi; ds[tl] = B[bi].depth; ++tl;
            }
            if (rem != 0 || huffman_depth(ds, tl) > t.deadline) {
                // Fallback to pure raw bits!
                tl = 0; rem = t.mask;
                while (rem && tl < 46) {
                    int bit = ctz64(rem); rem &= (rem - 1);
                    if (raw_to_b[bit] < 0) return false;
                    int bi = raw_to_b[bit];
                    tmp[tl] = bi; ds[tl] = B[bi].depth; ++tl;
                }
                if (rem != 0 || huffman_depth(ds, tl) > t.deadline) return false;
            }
            t.solved = false; t.rep_len = tl; t.dist = tl - 1;
            std::memcpy(t.rep, tmp, tl * sizeof(int));
            return true;
        };

        for (size_t i = 0; i < E.size(); ++i) {
            st[i].mask = E[i].mask;
            st[i].deadline = E[i].deadline;
            st[i].solved = false;
            st[i].solved_bi = -1;
            if (!greedy_init(st[i])) return false;
        }

        auto eval_cand = [&](const STarget& t, uint64_t wm, int wd, int wi, int* orep, int* olen) -> int {
            if (wm == t.mask && wd <= t.deadline) {
                if (orep) { orep[0] = wi; *olen = 1; }
                return 0;
            }
            if (t.dist >= 2 && wd <= t.deadline - 1) {
                auto it = in_B.find(t.mask ^ wm);
                if (it != in_B.end() && B[it->second].depth <= t.deadline - 1) {
                    if (orep) { orep[0] = wi; orep[1] = it->second; *olen = 2; }
                    return 1;
                }
            }
            if (t.dist >= 3 && wd <= t.deadline - 1) {
                int pi = pair_ht.find(t.mask ^ wm);
                if (pi >= 0) {
                    int a = pair_ht.vals[pi] >> 12, b = pair_ht.vals[pi] & 0xFFF;
                    int ds[3] = {wd, B[a].depth, B[b].depth};
                    if (huffman_depth(ds, 3) <= t.deadline) {
                        if (orep) { orep[0] = wi; orep[1] = a; orep[2] = b; *olen = 3; }
                        return 2;
                    }
                }
            }
            if (t.dist >= 2 && wd <= t.deadline - 1) {
                for (int i = 0; i < t.rep_len; ++i) {
                    uint64_t need = wm ^ B[t.rep[i]].mask;
                    for (int j = i + 1; j < t.rep_len; ++j) {
                        if (B[t.rep[j]].mask == need) {
                            int tmp[48], tl = 0, ds[48];
                            for (int q = 0; q < t.rep_len; ++q) {
                                if (q == i || q == j) continue;
                                tmp[tl] = t.rep[q]; ds[tl] = B[t.rep[q]].depth; ++tl;
                            }
                            tmp[tl] = wi; ds[tl] = wd; ++tl;
                            if (huffman_depth(ds, tl) <= t.deadline) {
                                if (orep) { std::memcpy(orep, tmp, tl * sizeof(int)); *olen = tl; }
                                return tl - 1;
                            }
                        }
                    }
                }
            }
            return t.dist;
        };

        int top_k = 1 + (int)(rng() % 3);
        int new_gates = 0;
        while (true) {
            std::vector<int> act;
            int max_dist = 0;
            for (int i = 0; i < (int)st.size(); ++i) {
                if (!st[i].solved) { act.push_back(i); max_dist = std::max(max_dist, st[i].dist); }
            }
            if (act.empty()) break;
            if (new_gates + max_dist > gate_limit) return false; // exact lower-bound prune!
            if (new_gates >= gate_limit) return false;

            int ci = -1, cj = -1, cd = 0;
            uint64_t cm = 0;

            // Step 1: Any dist == 1 target?
            struct Cand { int i, j, d; uint64_t m; double sc; };
            std::vector<Cand> cands;
            for (int ti : act) {
                if (st[ti].dist == 1) {
                    int a = st[ti].rep[0], b = st[ti].rep[1];
                    int d = std::max(B[a].depth, B[b].depth) + 1;
                    if (d > st[ti].deadline) {
                        int pi = pair_ht.find(st[ti].mask);
                        if (pi >= 0 && pair_ht.depths[pi] <= st[ti].deadline) {
                            a = pair_ht.vals[pi] >> 12; b = pair_ht.vals[pi] & 0xFFF; d = pair_ht.depths[pi];
                        } else continue;
                    }
                    double sc = 100.0;
                    for (int tj : act) {
                        if (tj == ti) continue;
                        int nd = eval_cand(st[tj], st[ti].mask, d, -1, nullptr, nullptr);
                        if (nd < st[tj].dist) sc += 20.0 * (st[tj].dist - nd);
                    }
                    sc -= 0.1 * d;
                    cands.push_back({a, b, d, st[ti].mask, sc});
                }
            }
            if (!cands.empty()) {
                std::sort(cands.begin(), cands.end(), [](const Cand& x, const Cand& y) { return x.sc > y.sc; });
                int ke = 1;
                while (ke < (int)cands.size() && ke < top_k && cands[ke].sc >= cands[0].sc - 0.5) ++ke;
                int pk = (ke == 1) ? 0 : (int)(rng() % ke);
                ci = cands[pk].i; cj = cands[pk].j; cm = cands[pk].m; cd = cands[pk].d;
            } else {
                // Step 2: Evaluate candidate pairs B[i] ^ B[j]
                int nB = (int)B.size();
                int max_dl = 0;
                for (int ti : act) max_dl = std::max(max_dl, st[ti].deadline - 1);
                double best_sc = -1e18;
                for (int i = 0; i < nB; ++i) {
                    if (B[i].depth >= max_dl) continue;
                    for (int j = i + 1; j < nB; ++j) {
                        if (B[j].depth >= max_dl) continue;
                        uint64_t wm = B[i].mask ^ B[j].mask;
                        if (wm == 0) continue;
                        int wd = std::max(B[i].depth, B[j].depth) + 1;
                        auto it = in_B.find(wm);
                        if (it != in_B.end() && B[it->second].depth <= wd) continue;
                        int pi = pair_ht.find(wm);
                        if (pi >= 0 && pair_ht.vals[pi] != ((i << 12) | j)) continue;
                        int gain = 0;
                        double sq = 0.0;
                        for (int ti : act) {
                            if (wd > st[ti].deadline - 1) continue;
                            int nd = eval_cand(st[ti], wm, wd, -1, nullptr, nullptr);
                            if (nd < st[ti].dist) {
                                gain += (st[ti].dist - nd);
                                sq += (double)(st[ti].dist * st[ti].dist - nd * nd);
                            }
                        }
                        if (gain == 0) continue;
                        double sc = gain * 100.0 + sq * 2.0 - 0.2 * wd;
                        if (sc > best_sc - 25.0) {
                            if (sc > best_sc) best_sc = sc;
                            cands.push_back({i, j, wd, wm, sc});
                        }
                    }
                }
                if (cands.empty()) {
                    const auto& t = st[act[0]];
                    int a = 0, b = 1;
                    if (B[t.rep[b]].depth < B[t.rep[a]].depth) std::swap(a, b);
                    for (int q = 2; q < t.rep_len; ++q) {
                        if (B[t.rep[q]].depth < B[t.rep[a]].depth) { b = a; a = q; }
                        else if (B[t.rep[q]].depth < B[t.rep[b]].depth) { b = q; }
                    }
                    ci = t.rep[a]; cj = t.rep[b];
                    cm = B[ci].mask ^ B[cj].mask;
                    cd = std::max(B[ci].depth, B[cj].depth) + 1;
                } else {
                    std::sort(cands.begin(), cands.end(), [](const Cand& x, const Cand& y) { return x.sc > y.sc; });
                    int ke = 1;
                    while (ke < (int)cands.size() && ke < top_k && cands[ke].sc >= cands[0].sc - 15.0) ++ke;
                    int pk = (ke == 1) ? 0 : (int)(rng() % ke);
                    ci = cands[pk].i; cj = cands[pk].j; cm = cands[pk].m; cd = cands[pk].d;
                }
            }

            int wi = add_B({cm, 0, cd, -1, ci, cj});
            ++new_gates;
            for (int ti : act) {
                int tmp[48], tl = 0;
                int nd = eval_cand(st[ti], cm, cd, wi, tmp, &tl);
                if (nd < st[ti].dist) {
                    st[ti].dist = nd;
                    st[ti].rep_len = tl;
                    std::memcpy(st[ti].rep, tmp, tl * sizeof(int));
                    if (nd == 0) { st[ti].solved = true; st[ti].solved_bi = wi; }
                }
            }
        }
        for (size_t i = 0; i < E.size(); ++i) solved_bidx[i] = st[i].solved_bi;
    }

    // ========================================================================
    // Splice PRE + new_gates + POST back into a verified DagCircuit!
    // ========================================================================
    int nB = (int)B.size();
    std::vector<bool> b_live(nB, false);
    std::function<void(int)> mark_b = [&](int bi) {
        if (bi < n_pre_B || b_live[bi]) return;
        b_live[bi] = true;
        mark_b(B[bi].p1);
        mark_b(B[bi].p2);
    };
    for (int bi : solved_bidx) mark_b(bi);

    // Check required strict polarities for exits
    std::vector<uint8_t> req_pol(nB, 0);
    for (size_t i = 0; i < E.size(); ++i) {
        if (E[i].strict_pol) req_pol[solved_bidx[i]] |= (uint8_t)(1 << E[i].pol);
    }

    // Build new circuit: first PRE gates, then new B gates, then POST gates!
    DagCircuit nc;
    nc.msb_first = c.msb_first;
    nc.gates.reserve(c.gates.size() + 4);

    std::vector<int> old_to_new(N, -1);
    std::vector<uint8_t> old_flip(N, 0); // 1 if new wire has opposite polarity from old wire!
    std::vector<uint8_t> new_pol(8, 0);
    for (int i = 0; i < 8; ++i) old_to_new[i] = i;

    // 1. Emit PRE gates
    for (int i = 0; i < ng; ++i) {
        int w = 8 + i;
        if (!fromD[w]) {
            int nw = 8 + (int)nc.gates.size();
            nc.gates.push_back({c.gates[i].op, old_to_new[c.gates[i].in1], old_to_new[c.gates[i].in2]});
            old_to_new[w] = nw;
            new_pol.push_back(m.pol[w]);
        }
    }

    // 2. Emit live new B gates
    std::vector<int> b_to_w0(nB, -1), b_to_w1(nB, -1);
    for (int bi = 0; bi < n_pre_B; ++bi) {
        int nw = old_to_new[B[bi].orig_w];
        if (B[bi].pol == 0) b_to_w0[bi] = nw;
        else b_to_w1[bi] = nw;
    }
    int emitted_new = 0;
    for (int bi = n_pre_B; bi < nB; ++bi) {
        if (!b_live[bi]) continue;
        int p1 = B[bi].p1, p2 = B[bi].p2;
        int u = (b_to_w0[p1] >= 0) ? b_to_w0[p1] : b_to_w1[p1];
        int v = (b_to_w0[p2] >= 0) ? b_to_w0[p2] : b_to_w1[p2];
        if (u < 0 || v < 0) return false;
        uint8_t bp = new_pol[u] ^ new_pol[v];
        uint8_t rp = req_pol[bi];
        bool e0 = (rp == 0) || (rp & 1);
        bool e1 = (rp & 2) != 0;
        if (e0) {
            int nw = 8 + (int)nc.gates.size();
            nc.gates.push_back({bp == 0 ? OP_XOR : OP_XNOR, u, v});
            new_pol.push_back(0);
            b_to_w0[bi] = nw;
            ++emitted_new;
        }
        if (e1) {
            int nw = 8 + (int)nc.gates.size();
            nc.gates.push_back({bp == 1 ? OP_XOR : OP_XNOR, u, v});
            new_pol.push_back(1);
            b_to_w1[bi] = nw;
            ++emitted_new;
        }
    }
    if (emitted_new > gate_limit) return false;

    // Bind exit wires E -> new wires!
    for (size_t i = 0; i < E.size(); ++i) {
        int bi = solved_bidx[i];
        int nw = -1;
        if (E[i].strict_pol) {
            nw = (E[i].pol == 0) ? b_to_w0[bi] : b_to_w1[bi];
            if (nw < 0) return false; // e.g., raw PRE wire with wrong polarity!
        } else {
            nw = (E[i].pol == 0 && b_to_w0[bi] >= 0) ? b_to_w0[bi]
               : (E[i].pol == 1 && b_to_w1[bi] >= 0) ? b_to_w1[bi]
               : (b_to_w0[bi] >= 0 ? b_to_w0[bi] : b_to_w1[bi]);
        }
        old_to_new[E[i].orig_wire] = nw;
        old_flip[E[i].orig_wire] = new_pol[nw] ^ E[i].pol;
    }

    // 3. Emit POST gates (absorbing any old_flip on linear gates!)
    for (int i = 0; i < ng; ++i) {
        int w = 8 + i;
        if (!inD[w] && fromD[w]) {
            const auto& g = c.gates[i];
            int n1 = old_to_new[g.in1], n2 = old_to_new[g.in2];
            uint8_t f1 = old_flip[g.in1], f2 = old_flip[g.in2];
            if (g.op == OP_AND) {
                if (f1 || f2) return false;
                int nw = 8 + (int)nc.gates.size();
                nc.gates.push_back({OP_AND, n1, n2});
                old_to_new[w] = nw;
                new_pol.push_back(0);
            } else {
                GateOp op = g.op;
                if (f1 ^ f2) op = (op == OP_XOR) ? OP_XNOR : OP_XOR;
                int nw = 8 + (int)nc.gates.size();
                nc.gates.push_back({op, n1, n2});
                old_to_new[w] = nw;
                new_pol.push_back(m.pol[w]);
            }
        }
    }
    for (int o = 0; o < 8; ++o) {
        if (old_flip[c.out_wire[o]]) return false;
        nc.out_wire[o] = old_to_new[c.out_wire[o]];
    }

    peephole_cleanup(nc, max_gd);
    if (!verify_dag(nc)) return false;
    if (nc.GD > max_gd) return false;
    if (nc.A != c.A || nc.AD > c.AD) return false;

    int delta = nc.G - c.G;
    if (delta <= max_delta_accept) {
        if (out_delta) *out_delta = delta;
        c = std::move(nc);
        return true;
    }
    return false;
}

// ============================================================================
// S3 Zero-Downstream-Shift AND-Gate Kick: (L, R) -> (XNOR(L, R), R) or (L, XNOR(L, R))
// ============================================================================
static bool try_s3_kick(DagCircuit& c, int max_gd, std::mt19937_64& rng) {
    int ng = (int)c.gates.size();
    std::vector<int> and_idx;
    for (int i = 0; i < ng; ++i) if (c.gates[i].op == OP_AND) and_idx.push_back(i);
    if (and_idx.empty()) return false;
    int ai = and_idx[rng() % and_idx.size()];
    int L = c.gates[ai].in1, R = c.gates[ai].in2;
    bool flip_L = (rng() & 1) != 0;

    // Insert new gate XNOR(L, R) right before gate ai!
    DagCircuit nc;
    nc.msb_first = c.msb_first;
    nc.gates.reserve(ng + 1);
    int new_w = 8 + ai;
    auto shift_w = [&](int w) { return (w >= new_w) ? (w + 1) : w; };
    for (int i = 0; i < ai; ++i) nc.gates.push_back(c.gates[i]);
    nc.gates.push_back({OP_XNOR, L, R}); // index ai -> wire new_w
    Gate ag = c.gates[ai];
    if (flip_L) ag.in1 = new_w; else ag.in2 = new_w;
    nc.gates.push_back(ag);
    for (int i = ai + 1; i < ng; ++i) {
        nc.gates.push_back({c.gates[i].op, shift_w(c.gates[i].in1), shift_w(c.gates[i].in2)});
    }
    for (int o = 0; o < 8; ++o) nc.out_wire[o] = shift_w(c.out_wire[o]);

    peephole_cleanup(nc, max_gd);
    if (!verify_dag(nc) || nc.GD > max_gd) return false;

    // Run 12 immediate LNS compression moves to see if it compresses below c.G!
    for (int t = 0; t < 16; ++t) {
        try_window_lns(nc, max_gd, rng, 0);
        if (nc.G < c.G) { c = std::move(nc); return true; }
    }
    if (nc.G <= c.G) { c = std::move(nc); return true; }
    return false;
}

// ============================================================================
// 16-Core Parallel Record Smasher with SA Uphill Escape + Pareto Front!
// ============================================================================
int main(int argc, char** argv) {
    std::string in_path = (argc >= 2) ? argv[1] : "search/nist_cache/aes-sbox-a28-ad5-g128-gd20-xx100-27.circ.txt";
    std::string tag = (argc >= 3) ? argv[2] : "dag_lns";
    int max_gd = (argc >= 4) ? std::atoi(argv[3]) : 99;
    int budget_sec = (argc >= 5) ? std::atoi(argv[4]) : 30;
    int n_threads = (argc >= 6) ? std::atoi(argv[5]) : (int)std::thread::hardware_concurrency();
    bool inv_mode = (in_path.find("invsbox") != std::string::npos);
    init_aes(inv_mode);
    if (n_threads < 1) n_threads = 1;

    DagCircuit base;
    if (!load_ncff(in_path, base)) {
        std::cerr << "ERROR: failed to load/verify " << in_path << "\n";
        return 1;
    }
    if (max_gd == 0) max_gd = base.GD;
    std::cout << "[LOAD] " << in_path << " | A=" << base.A << " AD=" << base.AD
              << " G=" << base.G << " GD=" << base.GD << " XX=" << base.XX
              << " | max_gd=" << max_gd << " | budget=" << budget_sec << "s | threads=" << n_threads
              << "\n" << std::flush;

    std::mutex mtx;
    std::map<int, DagCircuit> pareto;
    pareto[base.GD] = base;
    DagCircuit gbest = base;
    std::atomic<uint64_t> total_moves{0};
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rng(0xD1B54A32D192ED03ULL ^ ((uint64_t)(tid + 1) * 0x94D049BB133111EBULL));
        DagCircuit cur = base;
        peephole_cleanup(cur, max_gd);
        verify_dag(cur);
        int stag = 0;
        // Diversify threads: half stay tight at max_gd, half explore slightly tighter/looser GD!
        int th_max_gd = max_gd;
        if (max_gd > 25 && (tid % 4 == 1)) th_max_gd = base.GD;
        if (max_gd > 25 && (tid % 4 == 2)) th_max_gd = std::max(14, base.GD - 1);

        while (true) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el >= budget_sec) break;

            int max_delta = -1;
            if ((rng() % 4) == 0) max_delta = 0;
            // SA uphill escape when stuck!
            if (stag > 180 && cur.G <= gbest.G + 3 && (rng() % 18) == 0) max_delta = 1;
            if (stag > 500 && cur.G <= gbest.G + 4 && (rng() % 25) == 0) max_delta = 2;

            int delta = 0;
            bool ok = try_window_lns(cur, th_max_gd, rng, max_delta, &delta);
            total_moves.fetch_add(1, std::memory_order_relaxed);

            if (ok && delta < 0) {
                stag = 0;
            } else {
                ++stag;
                if (stag == 350 || stag == 800) {
                    if (try_s3_kick(cur, th_max_gd, rng)) stag = 0;
                }
                if (stag > 1600 || cur.G > gbest.G + 6) {
                    std::lock_guard<std::mutex> lk(mtx);
                    // Restart from either gbest or a random Pareto point!
                    if (!pareto.empty() && (rng() & 1)) {
                        auto it = pareto.begin();
                        std::advance(it, rng() % pareto.size());
                        if (it->second.GD <= th_max_gd) cur = it->second;
                        else cur = gbest;
                    } else {
                        cur = gbest;
                    }
                    stag = 0;
                }
            }

            if (cur.G <= gbest.G + 4) {
                std::lock_guard<std::mutex> lk(mtx);
                bool dominated = false;
                for (const auto& [gd, bc] : pareto) {
                    if (gd <= cur.GD && bc.G <= cur.G) { dominated = true; break; }
                }
                if (!dominated) {
                    for (auto it = pareto.begin(); it != pareto.end(); ) {
                        if (it->first >= cur.GD && it->second.G >= cur.G) it = pareto.erase(it);
                        else ++it;
                    }
                    pareto[cur.GD] = cur;
                    if (cur.G < gbest.G || (cur.G == gbest.G && cur.GD < gbest.GD)) gbest = cur;
                    std::string cname = std::string(IS_INV_MODE ? "aes-invsbox-a" : "aes-sbox-a")
                        + std::to_string(cur.A) + "-ad" + std::to_string(cur.AD)
                        + "-g" + std::to_string(cur.G) + "-gd" + std::to_string(cur.GD)
                        + "-xx" + std::to_string(cur.XX) + "-" + std::to_string(cur.nXNOR);
                    std::string fname = "search/nist_cache/best_" + tag + "_" + cname + ".circ.txt";
                    export_ncff(cur, fname, cname);
                    double now = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    std::cout << "  [PARETO @ " << std::fixed << std::setprecision(1) << now << "s | moves="
                              << total_moves.load() << "] A=" << cur.A << " AD=" << cur.AD
                              << " G=" << cur.G << " GD=" << cur.GD
                              << " XX=" << cur.XX << " (X=" << cur.nXOR << ", XN=" << cur.nXNOR
                              << ") -> " << fname << "\n" << std::flush;
                }
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    std::cout << "\n=== FINAL PARETO FRONT (" << tag << ", " << total_moves.load() << " LNS moves) ===\n";
    for (const auto& [gd, c] : pareto) {
        std::cout << "  A=" << c.A << " AD=" << c.AD << " G=" << c.G << " GD=" << c.GD
                  << " XX=" << c.XX << " (X=" << c.nXOR << ", XN=" << c.nXNOR << ")\n";
    }
    return 0;
}
