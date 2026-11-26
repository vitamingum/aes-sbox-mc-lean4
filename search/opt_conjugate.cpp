// search/opt_conjugate.cpp
// 16-Core 2,040-Automorphism Top+Bottom Surgical Conjugate Optimizer!
// Keeps the exact optimized middle subgraph (MID) of ANY verified AES S-box circuit frozen,
// conjugates Layer-0 (TOP) by P(x) = c * x^(2^k) and Output Layer (BOT) by A * Q * A^-1,
// re-synthesizes TOP and BOT via fast multi-start RNBP/BP-XOR across all 2,040 (c, k),
// and exports the best verified 256/256 FIPS-197 circuits for further DAG-LNS polishing!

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

static uint8_t SBOX[256], A_INV[256];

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

static uint8_t gf_frob(uint8_t x, int p) {
    p = ((p % 8) + 8) % 8;
    for (int i = 0; i < p; ++i) x = gf_mul(x, x);
    return x;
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

static uint8_t affine_A(uint8_t x) {
    uint8_t y = x;
    for (int s = 1; s <= 4; ++s) y ^= (uint8_t)((x << s) | (x >> (8 - s)));
    return y;
}

static void init_aes() {
    for (int x = 0; x < 256; ++x) {
        SBOX[x] = (uint8_t)(affine_A(gf_inv((uint8_t)x)) ^ 0x63);
        A_INV[affine_A((uint8_t)x)] = (uint8_t)x;
    }
}

enum GateOp : uint8_t { OP_XOR = 0, OP_XNOR = 1, OP_AND = 2 };
struct Gate { GateOp op; int in1, in2; };
struct DagCircuit {
    std::vector<Gate> gates;
    int out_wire[8] = {};
    bool msb_first = true;
    int A = 0, AD = 0, G = 0, GD = 0, XX = 0, nXOR = 0, nXNOR = 0;
};

static bool verify_dag(DagCircuit& c) {
    int ng = (int)c.gates.size(), N = 8 + ng;
    std::vector<int> d(N, 0), ad(N, 0);
    int nA = 0, nX = 0, nXN = 0;
    for (int i = 0; i < ng; ++i) {
        const auto& g = c.gates[i];
        int w = 8 + i;
        if (g.in1 < 0 || g.in1 >= w || g.in2 < 0 || g.in2 >= w) return false;
        d[w] = std::max(d[g.in1], d[g.in2]) + 1;
        ad[w] = std::max(ad[g.in1], ad[g.in2]) + (g.op == OP_AND ? 1 : 0);
        if (g.op == OP_AND) ++nA; else if (g.op == OP_XOR) ++nX; else ++nXN;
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
            t0[w] = t0[a] ^ t0[b]; t1[w] = t1[a] ^ t1[b]; t2[w] = t2[a] ^ t2[b]; t3[w] = t3[a] ^ t3[b];
        } else if (g.op == OP_XNOR) {
            t0[w] = ~(t0[a] ^ t0[b]); t1[w] = ~(t1[a] ^ t1[b]); t2[w] = ~(t2[a] ^ t2[b]); t3[w] = ~(t3[a] ^ t3[b]);
        } else {
            t0[w] = t0[a] & t0[b]; t1[w] = t1[a] & t1[b]; t2[w] = t2[a] & t2[b]; t3[w] = t3[a] & t3[b];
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
        if (y != SBOX[x]) return false;
    }
    c.A = nA; c.AD = mad; c.G = ng; c.GD = gd; c.XX = nX + nXN; c.nXOR = nX; c.nXNOR = nXN;
    return true;
}

static bool load_ncff(const std::string& path, DagCircuit& c) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line;
    bool in_slp = false;
    std::unordered_map<std::string, int> wmap;
    for (int i = 0; i < 8; ++i) wmap["U" + std::to_string(i)] = i;
    c.gates.clear();
    while (std::getline(in, line)) {
        auto s = line.find_first_not_of(" \t\r\n");
        if (s == std::string::npos) continue;
        line = line.substr(s);
        while (!line.empty() && (line.back() == ' ' || line.back() == '\t' || line.back() == '\r' || line.back() == '\n'))
            line.pop_back();
        if (line == "begin SLP") { in_slp = true; continue; }
        if (line == "end SLP") break;
        if (!in_slp || line[0] == '%' || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string op, out, a, b;
        if (!(iss >> op >> out >> a >> b)) continue;
        GateOp gop;
        if (op == "XOR") gop = OP_XOR; else if (op == "XNOR") gop = OP_XNOR; else if (op == "AND") gop = OP_AND; else continue;
        int w = 8 + (int)c.gates.size();
        c.gates.push_back({gop, wmap[a], wmap[b]});
        wmap[out] = w;
    }
    for (int o = 0; o < 8; ++o) c.out_wire[o] = wmap["S" + std::to_string(o)];
    c.msb_first = true;
    if (verify_dag(c)) return true;
    c.msb_first = false;
    return verify_dag(c);
}

static void export_ncff(const DagCircuit& c, const std::string& out_path, const std::string& cname) {
    int N = 8 + (int)c.gates.size();
    std::vector<std::string> names(N);
    for (int i = 0; i < 8; ++i) names[i] = "U" + std::to_string(i);
    std::vector<int> is_out(N, -1);
    for (int o = 0; o < 8; ++o) is_out[c.out_wire[o]] = o;
    int a_cnt = 0, t_cnt = 0;
    for (int i = 0; i < (int)c.gates.size(); ++i) {
        int w = 8 + i;
        if (is_out[w] >= 0) names[w] = "S" + std::to_string(is_out[w]);
        else if (c.gates[i].op == OP_AND) names[w] = "a" + std::to_string(++a_cnt);
        else names[w] = "t" + std::to_string(++t_cnt);
    }
    std::ofstream out(out_path);
    out << "%NCFF-0.1-2026 (NIST Circuit File Format)\n\n";
    out << "## Circuit\n";
    out << "begin circuit " << cname << "\n\n";
    out << "  % Description: AES Sbox Forward, compatible with NIST-FIPS 197\n";
    out << "  % Tally of gates (" << c.G << "): " << c.A << " AND; " << c.nXOR << " XOR; " << c.nXNOR << " XNOR\n";
    out << "  % Gate depth " << c.GD << "; AND depth " << c.AD << "\n\n";
    out << "Inputs: U0:U7\nOutputs: S0:S7\n";
    out << "Internal: a1:a" << a_cnt << " t1:t" << t_cnt << "\n";
    out << "GateSyntax: GateName Output Inputs\n\nbegin SLP\n";
    for (int i = 0; i < (int)c.gates.size(); ++i) {
        const auto& g = c.gates[i];
        const char* op = (g.op == OP_AND ? "AND" : g.op == OP_XOR ? "XOR" : "XNOR");
        out << op << " " << names[8 + i] << " " << names[g.in1] << " " << names[g.in2] << "\n";
    }
    out << "end SLP\nend circuit\n";
}

// ============================================================================
// Fast Linear-Set RNBP Synthesizer (from initial basis B0 -> target masks T)
// ============================================================================
struct FastHT {
    static constexpr int CAP = 65536;
    static constexpr int MASK = CAP - 1;
    uint64_t keys[CAP];
    int vals[CAP];
    int count = 0;
    void clear() { std::memset(keys, 0, sizeof(keys)); count = 0; }
    static inline uint32_t h64(uint64_t x) {
        x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33;
        return (uint32_t)x & MASK;
    }
    inline void insert(uint64_t k, int v) {
        if (count >= (CAP * 3) / 4) return;
        uint32_t idx = h64(k);
        while (keys[idx] != 0) {
            if (keys[idx] == k) return;
            idx = (idx + 1) & MASK;
        }
        keys[idx] = k; vals[idx] = v; ++count;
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

struct LinStep { int p1, p2; uint64_t mask; };

static bool synth_linear_rnbp(const std::vector<uint64_t>& B0, const std::vector<uint64_t>& T,
                              int raw_to_b[64], int max_steps, int top_k, std::mt19937_64& rng,
                              std::vector<LinStep>& steps, std::vector<int>& t_bidx) {
    std::vector<uint64_t> B = B0;
    std::unordered_map<uint64_t, int> in_B;
    in_B.reserve(512);
    thread_local FastHT pair_ht;
    pair_ht.clear();

    auto add_b = [&](uint64_t m) -> int {
        int idx = (int)B.size();
        B.push_back(m);
        if (in_B.find(m) == in_B.end()) in_B[m] = idx;
        for (int i = 0; i < idx; ++i) {
            uint64_t pm = B[i] ^ m;
            if (pm) pair_ht.insert(pm, (i << 12) | idx);
        }
        return idx;
    };
    for (int i = 0; i < (int)B0.size(); ++i) {
        if (in_B.find(B0[i]) == in_B.end()) in_B[B0[i]] = i;
        for (int j = 0; j < i; ++j) {
            uint64_t pm = B0[i] ^ B0[j];
            if (pm) pair_ht.insert(pm, (j << 12) | i);
        }
    }

    struct ST {
        uint64_t mask;
        bool solved;
        int bi;
        int rep[48];
        int len;
        int dist;
    };
    std::vector<ST> st(T.size());

    auto greedy_init = [&](ST& t) -> bool {
        auto it = in_B.find(t.mask);
        if (it != in_B.end()) { t.solved = true; t.bi = it->second; t.dist = 0; t.len = 1; t.rep[0] = it->second; return true; }
        int pi = pair_ht.find(t.mask);
        if (pi >= 0) {
            t.solved = false; t.dist = 1; t.len = 2;
            t.rep[0] = pair_ht.vals[pi] >> 12; t.rep[1] = pair_ht.vals[pi] & 0xFFF;
            return true;
        }
        for (int u = 0; u < (int)B.size(); ++u) {
            int p2 = pair_ht.find(t.mask ^ B[u]);
            if (p2 >= 0) {
                t.solved = false; t.dist = 2; t.len = 3;
                t.rep[0] = u; t.rep[1] = pair_ht.vals[p2] >> 12; t.rep[2] = pair_ht.vals[p2] & 0xFFF;
                return true;
            }
        }
        uint64_t rem = t.mask;
        int tl = 0;
        while (rem && tl < 42) {
            int rp = popcnt64(rem);
            if (rp <= 1) break;
            auto it2 = in_B.find(rem);
            if (it2 != in_B.end()) { t.rep[tl++] = it2->second; rem = 0; break; }
            int p2 = pair_ht.find(rem);
            if (p2 >= 0) { t.rep[tl++] = pair_ht.vals[p2] >> 12; t.rep[tl++] = pair_ht.vals[p2] & 0xFFF; rem = 0; break; }
            int best_b = -1, best_drop = 1;
            for (int b = 0; b < (int)B.size(); ++b) {
                int drop = rp - popcnt64(rem ^ B[b]);
                if (drop > best_drop) { best_drop = drop; best_b = b; }
            }
            if (best_b < 0) break;
            t.rep[tl++] = best_b;
            rem ^= B[best_b];
        }
        while (rem && tl < 46) {
            int bit = ctz64(rem); rem &= (rem - 1);
            if (raw_to_b[bit] < 0) return false;
            t.rep[tl++] = raw_to_b[bit];
        }
        if (rem != 0) return false;
        t.solved = false; t.len = tl; t.dist = tl - 1;
        return true;
    };

    for (size_t i = 0; i < T.size(); ++i) {
        st[i].mask = T[i]; st[i].solved = false; st[i].bi = -1;
        if (!greedy_init(st[i])) return false;
    }

    auto eval_c = [&](const ST& t, uint64_t wm, int wi, int* orep, int* olen) -> int {
        if (wm == t.mask) { if (orep) { orep[0] = wi; *olen = 1; } return 0; }
        if (t.dist >= 2) {
            auto it = in_B.find(t.mask ^ wm);
            if (it != in_B.end()) { if (orep) { orep[0] = wi; orep[1] = it->second; *olen = 2; } return 1; }
        }
        if (t.dist >= 3) {
            int pi = pair_ht.find(t.mask ^ wm);
            if (pi >= 0) {
                if (orep) { orep[0] = wi; orep[1] = pair_ht.vals[pi] >> 12; orep[2] = pair_ht.vals[pi] & 0xFFF; *olen = 3; }
                return 2;
            }
        }
        if (t.dist >= 2) {
            for (int i = 0; i < t.len; ++i) {
                uint64_t need = wm ^ B[t.rep[i]];
                for (int j = i + 1; j < t.len; ++j) {
                    if (B[t.rep[j]] == need) {
                        if (orep) {
                            int tl = 0;
                            for (int q = 0; q < t.len; ++q) if (q != i && q != j) orep[tl++] = t.rep[q];
                            orep[tl++] = wi; *olen = tl;
                        }
                        return t.len - 2;
                    }
                }
            }
        }
        return t.dist;
    };

    steps.clear();
    while (true) {
        std::vector<int> act;
        int max_d = 0;
        for (int i = 0; i < (int)st.size(); ++i) if (!st[i].solved) { act.push_back(i); max_d = std::max(max_d, st[i].dist); }
        if (act.empty()) break;
        if ((int)steps.size() + max_d > max_steps) return false;

        int ci = -1, cj = -1;
        uint64_t cm = 0;
        struct Cand { int i, j; uint64_t m; double sc; };
        std::vector<Cand> cands;

        for (int ti : act) {
            if (st[ti].dist == 1) {
                int a = st[ti].rep[0], b = st[ti].rep[1];
                double sc = 100.0;
                for (int tj : act) if (tj != ti) {
                    int nd = eval_c(st[tj], st[ti].mask, -1, nullptr, nullptr);
                    if (nd < st[tj].dist) sc += 20.0 * (st[tj].dist - nd);
                }
                cands.push_back({a, b, st[ti].mask, sc});
            }
        }
        if (!cands.empty()) {
            std::sort(cands.begin(), cands.end(), [](const Cand& x, const Cand& y) { return x.sc > y.sc; });
            int ke = 1;
            while (ke < (int)cands.size() && ke < top_k && cands[ke].sc >= cands[0].sc - 0.5) ++ke;
            int pk = (ke == 1) ? 0 : (int)(rng() % ke);
            ci = cands[pk].i; cj = cands[pk].j; cm = cands[pk].m;
        } else {
            int nB = (int)B.size();
            double best_sc = -1e18;
            for (int i = 0; i < nB; ++i) {
                for (int j = i + 1; j < nB; ++j) {
                    uint64_t wm = B[i] ^ B[j];
                    if (wm == 0 || in_B.count(wm)) continue;
                    int pi = pair_ht.find(wm);
                    if (pi >= 0 && pair_ht.vals[pi] != ((i << 12) | j)) continue;
                    int gain = 0;
                    double sq = 0.0;
                    for (int ti : act) {
                        int nd = eval_c(st[ti], wm, -1, nullptr, nullptr);
                        if (nd < st[ti].dist) {
                            gain += (st[ti].dist - nd);
                            sq += (double)(st[ti].dist * st[ti].dist - nd * nd);
                        }
                    }
                    if (gain == 0) continue;
                    double sc = gain * 100.0 + sq * 2.0;
                    if (sc > best_sc - 20.0) {
                        if (sc > best_sc) best_sc = sc;
                        cands.push_back({i, j, wm, sc});
                    }
                }
            }
            if (cands.empty()) {
                ci = st[act[0]].rep[0]; cj = st[act[0]].rep[1]; cm = B[ci] ^ B[cj];
            } else {
                std::sort(cands.begin(), cands.end(), [](const Cand& x, const Cand& y) { return x.sc > y.sc; });
                int ke = 1;
                while (ke < (int)cands.size() && ke < top_k && cands[ke].sc >= cands[0].sc - 15.0) ++ke;
                int pk = (ke == 1) ? 0 : (int)(rng() % ke);
                ci = cands[pk].i; cj = cands[pk].j; cm = cands[pk].m;
            }
        }
        int wi = add_b(cm);
        steps.push_back({ci, cj, cm});
        for (int ti : act) {
            int tmp[48], tl = 0;
            int nd = eval_c(st[ti], cm, wi, tmp, &tl);
            if (nd < st[ti].dist) {
                st[ti].dist = nd; st[ti].len = tl; std::memcpy(st[ti].rep, tmp, tl * sizeof(int));
                if (nd == 0) { st[ti].solved = true; st[ti].bi = wi; }
            }
        }
    }
    t_bidx.resize(T.size());
    for (size_t i = 0; i < T.size(); ++i) t_bidx[i] = st[i].bi;
    return true;
}

int main(int argc, char** argv) {
    init_aes();
    std::string in_path = (argc >= 2) ? argv[1] : "search/nist_cache/aes-sbox-a28-ad5-g128-gd20-xx100-27.circ.txt";
    std::string tag = (argc >= 3) ? argv[2] : "conj";
    int restarts = (argc >= 4) ? std::atoi(argv[3]) : 6;
    int n_threads = (int)std::thread::hardware_concurrency();
    if (n_threads < 1) n_threads = 1;

    DagCircuit base;
    if (!load_ncff(in_path, base)) { std::cerr << "Failed to load " << in_path << "\n"; return 1; }

    int ng = (int)base.gates.size(), N = 8 + ng;
    std::vector<int> adepth(N, 0);
    std::vector<uint64_t> mask(N, 0);
    std::vector<uint8_t> pol(N, 0);
    for (int i = 0; i < 8; ++i) mask[i] = 1ULL << i;
    int ac = 0;
    for (int i = 0; i < ng; ++i) {
        const auto& g = base.gates[i];
        int w = 8 + i;
        adepth[w] = std::max(adepth[g.in1], adepth[g.in2]) + (g.op == OP_AND ? 1 : 0);
        if (g.op == OP_AND) { mask[w] = 1ULL << (8 + ac++); pol[w] = 0; }
        else if (g.op == OP_XOR) { mask[w] = mask[g.in1] ^ mask[g.in2]; pol[w] = pol[g.in1] ^ pol[g.in2]; }
        else { mask[w] = mask[g.in1] ^ mask[g.in2]; pol[w] = pol[g.in1] ^ pol[g.in2] ^ 1; }
    }
    // Partition gates into TOP (adepth == 0), BOT (adepth >= 1 && !feeds_and_trans), MID (rest)
    std::vector<bool> feeds_and_trans(N, false);
    for (int i = ng - 1; i >= 0; --i) {
        int w = 8 + i;
        if (base.gates[i].op == OP_AND || feeds_and_trans[w]) {
            feeds_and_trans[base.gates[i].in1] = true;
            feeds_and_trans[base.gates[i].in2] = true;
        }
    }
    int nTOP = 0, nMID = 0, nBOT = 0;
    std::vector<bool> is_top_exit(N, false);
    std::vector<bool> top_exit_strict(N, false);
    for (int i = 0; i < ng; ++i) {
        int w = 8 + i;
        if (adepth[w] == 0) ++nTOP;
        else if (base.gates[i].op != OP_AND && !feeds_and_trans[w]) ++nBOT;
        else {
            ++nMID;
            const auto& g = base.gates[i];
            if (adepth[g.in1] == 0) { is_top_exit[g.in1] = true; if (g.op == OP_AND) top_exit_strict[g.in1] = true; }
            if (adepth[g.in2] == 0) { is_top_exit[g.in2] = true; if (g.op == OP_AND) top_exit_strict[g.in2] = true; }
        }
    }
    std::vector<int> top_exits;
    for (int w = 0; w < N; ++w) if (is_top_exit[w]) top_exits.push_back(w);

    std::cout << "[CONJ] " << in_path << " | A=" << base.A << " AD=" << base.AD
              << " G=" << base.G << " GD=" << base.GD
              << " | split: TOP=" << nTOP << " (exits=" << top_exits.size() << ") MID=" << nMID << " BOT=" << nBOT
              << " | sweeping all 2,040 GF(2^8) conjugates (" << restarts << " restarts each)...\n" << std::flush;

    std::mutex mtx;
    DagCircuit best_G = base;
    int best_G_val = base.G + 20;
    int best_GD_val = 999;

    auto worker = [&](int tid) {
        std::mt19937_64 rng(0x517CC1B727220A95ULL ^ ((uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL));
        for (int idx = tid; idx < 255 * 8; idx += n_threads) {
            uint8_t c = (uint8_t)(1 + (idx / 8));
            int k = idx % 8;
            // Compute M_in and M_out
            uint8_t row_in[8] = {}, row_out[8] = {};
            for (int i = 0; i < 8; ++i) {
                uint8_t ei = (uint8_t)(1 << (base.msb_first ? (7 - i) : i));
                uint8_t pe = gf_mul(c, gf_frob(ei, k));
                uint8_t te = affine_A(gf_frob(gf_mul(c, A_INV[ei]), (8 - k) % 8));
                for (int j = 0; j < 8; ++j) {
                    if ((pe >> (base.msb_first ? (7 - j) : j)) & 1) row_in[j] |= (uint8_t)(1 << i);
                    if ((te >> (base.msb_first ? (7 - j) : j)) & 1) row_out[j] |= (uint8_t)(1 << i);
                }
            }
            uint8_t cout_byte = (uint8_t)(affine_A(gf_frob(gf_mul(c, A_INV[0x63]), (8 - k) % 8)) ^ 0x63);
            auto map_in = [&](uint64_t m) -> uint64_t {
                uint64_t res = m & ~0xFFULL, low = m & 0xFFULL;
                for (int j = 0; j < 8; ++j) if ((low >> j) & 1ULL) res ^= (uint64_t)row_in[j];
                return res;
            };

            // Conjugated TOP targets
            std::vector<uint64_t> T_top(top_exits.size());
            bool bad = false;
            for (size_t i = 0; i < top_exits.size(); ++i) {
                int w = top_exits[i];
                T_top[i] = map_in(mask[w]);
                if (top_exit_strict[w] && popcnt64(T_top[i]) == 1 && pol[w] == 1) { bad = true; break; }
            }
            if (bad) continue;

            // Conjugated BOT targets (S0..S7)
            std::vector<uint64_t> T_bot(8);
            uint8_t pol_bot[8];
            for (int j = 0; j < 8; ++j) {
                uint64_t m = 0;
                uint8_t cc = (uint8_t)((cout_byte >> (base.msb_first ? (7 - j) : j)) & 1);
                for (int i = 0; i < 8; ++i) {
                    if ((row_out[j] >> i) & 1) {
                        int ow = base.out_wire[i];
                        m ^= map_in(mask[ow]);
                        cc ^= pol[ow];
                    }
                }
                T_bot[j] = m; pol_bot[j] = cc;
                if (popcnt64(m) == 1 && cc == 1) { bad = true; break; }
            }
            if (bad) continue;

            // Synthesize best TOP across `restarts` tries
            std::vector<uint64_t> B_top0(8);
            int raw_top[64]; std::fill(raw_top, raw_top + 64, -1);
            for (int i = 0; i < 8; ++i) { B_top0[i] = 1ULL << i; raw_top[i] = i; }

            std::vector<LinStep> best_top_steps;
            std::vector<int> best_top_bi;
            int min_top = nTOP + 8;
            for (int r = 0; r < restarts; ++r) {
                std::vector<LinStep> st; std::vector<int> bi;
                if (synth_linear_rnbp(B_top0, T_top, raw_top, min_top - 1, r == 0 ? 1 : 3, rng, st, bi)) {
                    min_top = (int)st.size();
                    best_top_steps = std::move(st);
                    best_top_bi = std::move(bi);
                }
            }
            if (best_top_bi.empty()) continue;

            // Assemble TOP + MID to get exact basis for BOT!
            DagCircuit pre_bot;
            pre_bot.msb_first = base.msb_first;
            std::vector<uint64_t> pb_mask(8);
            std::vector<uint8_t> pb_pol(8, 0);
            for (int i = 0; i < 8; ++i) pb_mask[i] = 1ULL << i;

            int nB_top = 8 + (int)best_top_steps.size();
            std::vector<uint8_t> req_top(nB_top, 0);
            for (size_t i = 0; i < top_exits.size(); ++i) {
                int w = top_exits[i];
                if (top_exit_strict[w]) req_top[best_top_bi[i]] |= (uint8_t)(1 << pol[w]);
            }
            std::vector<int> tb0(nB_top, -1), tb1(nB_top, -1);
            for (int i = 0; i < 8; ++i) tb0[i] = i;
            for (int s = 0; s < (int)best_top_steps.size(); ++s) {
                int bi = 8 + s;
                int p1 = best_top_steps[s].p1, p2 = best_top_steps[s].p2;
                int u = (tb0[p1] >= 0) ? tb0[p1] : tb1[p1];
                int v = (tb0[p2] >= 0) ? tb0[p2] : tb1[p2];
                uint8_t bp = pb_pol[u] ^ pb_pol[v];
                uint8_t rp = req_top[bi];
                bool e0 = (rp == 0) || (rp & 1);
                bool e1 = (rp & 2) != 0;
                if (e0) {
                    int nw = 8 + (int)pre_bot.gates.size();
                    pre_bot.gates.push_back({bp == 0 ? OP_XOR : OP_XNOR, u, v});
                    pb_mask.push_back(pb_mask[u] ^ pb_mask[v]);
                    pb_pol.push_back(0);
                    tb0[bi] = nw;
                }
                if (e1) {
                    int nw = 8 + (int)pre_bot.gates.size();
                    pre_bot.gates.push_back({bp == 1 ? OP_XOR : OP_XNOR, u, v});
                    pb_mask.push_back(pb_mask[u] ^ pb_mask[v]);
                    pb_pol.push_back(1);
                    tb1[bi] = nw;
                }
            }

            std::vector<int> old_to_new(N, -1);
            std::vector<uint8_t> old_flip(N, 0);
            bool wire_ok = true;
            for (size_t i = 0; i < top_exits.size(); ++i) {
                int w = top_exits[i], bi = best_top_bi[i];
                int nw = -1;
                if (top_exit_strict[w]) {
                    nw = (pol[w] == 0) ? tb0[bi] : tb1[bi];
                    if (nw < 0) { wire_ok = false; break; }
                } else {
                    nw = (pol[w] == 0 && tb0[bi] >= 0) ? tb0[bi]
                       : (pol[w] == 1 && tb1[bi] >= 0) ? tb1[bi]
                       : (tb0[bi] >= 0 ? tb0[bi] : tb1[bi]);
                }
                old_to_new[w] = nw;
                old_flip[w] = pb_pol[nw] ^ pol[w];
            }
            if (!wire_ok) continue;

            // Emit MID gates unchanged!
            int mid_ac = 0;
            for (int i = 0; i < ng; ++i) {
                int w = 8 + i;
                if (adepth[w] == 0) continue;
                if (base.gates[i].op != OP_AND && !feeds_and_trans[w]) continue;
                const auto& g = base.gates[i];
                int n1 = old_to_new[g.in1], n2 = old_to_new[g.in2];
                uint8_t f1 = old_flip[g.in1], f2 = old_flip[g.in2];
                if (n1 < 0 || n2 < 0) { wire_ok = false; break; }
                int nw = 8 + (int)pre_bot.gates.size();
                if (g.op == OP_AND) {
                    if (f1 || f2) { wire_ok = false; break; }
                    pre_bot.gates.push_back({OP_AND, n1, n2});
                    pb_mask.push_back(1ULL << (8 + mid_ac++));
                    pb_pol.push_back(0);
                } else {
                    GateOp op = (f1 ^ f2) ? (g.op == OP_XOR ? OP_XNOR : OP_XOR) : g.op;
                    pre_bot.gates.push_back({op, n1, n2});
                    pb_mask.push_back(pb_mask[n1] ^ pb_mask[n2]);
                    pb_pol.push_back(pol[w]);
                }
                old_to_new[w] = nw;
            }
            if (!wire_ok) continue;

            // Synthesize BOT from pb_mask!
            int raw_bot[64]; std::fill(raw_bot, raw_bot + 64, -1);
            for (int wi = 0; wi < (int)pb_mask.size(); ++wi) {
                if (popcnt64(pb_mask[wi]) == 1 && pb_pol[wi] == 0) raw_bot[ctz64(pb_mask[wi])] = wi;
            }
            int bot_budget = best_G_val - (int)pre_bot.gates.size() + 3;
            if (bot_budget < 8) continue;

            std::vector<LinStep> best_bot_steps;
            std::vector<int> best_bot_bi;
            int min_bot = bot_budget;
            for (int r = 0; r < restarts; ++r) {
                std::vector<LinStep> st; std::vector<int> bi;
                if (synth_linear_rnbp(pb_mask, T_bot, raw_bot, min_bot - 1, r == 0 ? 1 : 3, rng, st, bi)) {
                    min_bot = (int)st.size();
                    best_bot_steps = std::move(st);
                    best_bot_bi = std::move(bi);
                }
            }
            if (best_bot_bi.empty()) continue;

            // Emit full circuit!
            DagCircuit full = pre_bot;
            int n_pre = (int)pb_mask.size();
            int nB_bot = n_pre + (int)best_bot_steps.size();
            std::vector<uint8_t> req_bot(nB_bot, 0);
            for (int o = 0; o < 8; ++o) req_bot[best_bot_bi[o]] |= (uint8_t)(1 << pol_bot[o]);
            std::vector<int> bb0(nB_bot, -1), bb1(nB_bot, -1);
            std::vector<uint8_t> fpol = pb_pol;
            for (int i = 0; i < n_pre; ++i) {
                if (pb_pol[i] == 0) bb0[i] = i; else bb1[i] = i;
            }
            for (int s = 0; s < (int)best_bot_steps.size(); ++s) {
                int bi = n_pre + s;
                int p1 = best_bot_steps[s].p1, p2 = best_bot_steps[s].p2;
                int u = (bb0[p1] >= 0) ? bb0[p1] : bb1[p1];
                int v = (bb0[p2] >= 0) ? bb0[p2] : bb1[p2];
                uint8_t bp = fpol[u] ^ fpol[v];
                uint8_t rp = req_bot[bi];
                bool e0 = (rp == 0) || (rp & 1);
                bool e1 = (rp & 2) != 0;
                if (e0) {
                    int nw = 8 + (int)full.gates.size();
                    full.gates.push_back({bp == 0 ? OP_XOR : OP_XNOR, u, v});
                    fpol.push_back(0); bb0[bi] = nw;
                }
                if (e1) {
                    int nw = 8 + (int)full.gates.size();
                    full.gates.push_back({bp == 1 ? OP_XOR : OP_XNOR, u, v});
                    fpol.push_back(1); bb1[bi] = nw;
                }
            }
            bool out_ok = true;
            for (int o = 0; o < 8; ++o) {
                int bi = best_bot_bi[o];
                int nw = (pol_bot[o] == 0) ? bb0[bi] : bb1[bi];
                if (nw < 0) { out_ok = false; break; }
                full.out_wire[o] = nw;
            }
            if (!out_ok || !verify_dag(full)) continue;

            std::lock_guard<std::mutex> lk(mtx);
            if (full.G < best_G_val || (full.G == best_G_val && full.GD < best_G.GD) || full.GD < best_GD_val) {
                if (full.G < best_G_val || (full.G == best_G_val && full.GD < best_G.GD)) {
                    best_G_val = full.G;
                    best_G = full;
                }
                if (full.GD < best_GD_val) best_GD_val = full.GD;
                std::string cname = "aes-sbox-a" + std::to_string(full.A) + "-ad" + std::to_string(full.AD)
                    + "-g" + std::to_string(full.G) + "-gd" + std::to_string(full.GD)
                    + "-xx" + std::to_string(full.XX) + "-" + std::to_string(full.nXNOR);
                std::string fname = "search/nist_cache/conj_" + tag + "_" + cname + ".circ.txt";
                export_ncff(full, fname, cname);
                std::cout << "  [HIT c=0x" << std::hex << (int)c << std::dec << " k=" << k
                          << "] A=" << full.A << " AD=" << full.AD << " G=" << full.G
                          << " GD=" << full.GD << " XX=" << full.XX << " (TOP=" << best_top_steps.size()
                          << " MID=" << nMID << " BOT=" << best_bot_steps.size() << ") -> " << fname << "\n" << std::flush;
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    std::cout << "\n=== BEST CONJUGATE (" << tag << ") ===\n";
    std::cout << "  A=" << best_G.A << " AD=" << best_G.AD << " G=" << best_G.G << " GD=" << best_G.GD
              << " XX=" << best_G.XX << " (X=" << best_G.nXOR << ", XN=" << best_G.nXNOR << ")\n";
    return 0;
}
