// search/opt_linear_a28.cpp
// 16-Core Global Causal RNBP / A1 / Depth-Bounded Linear SLP Optimizer
// with GF(2^8) Automorphism Sweep + GL(2,F2)/Constant-Flip Gate Transforms
// Targets genuine NIST AES S-box Pareto records:
//   - A=28, AD=5: beat G=128 (GD=20) and GD=15 (G=150)
//   - A=28, AD=4: beat G=134 (GD=20), G=141 (GD=16), G=153 (GD=15), hunt GD<=14
//   - A=35, AD=3: beat G=139 (GD=27), G=147 (GD=20), G=157 (GD=15), hunt GD<=14
// Every emitted circuit is 256/256 FIPS-197 verified in {AND, XOR, XNOR} (zero NOT).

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
#include <queue>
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
// FIPS-197 AES S-box & GF(2^8) Arithmetic
// ============================================================================
static uint8_t SBOX[256];
static uint8_t TARGET_LUT[256];
static uint8_t A_INV[256];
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

static void init_aes(bool inv_mode) {
    IS_INV_MODE = inv_mode;
    for (int x = 0; x < 256; ++x) {
        uint8_t inv = gf_inv((uint8_t)x);
        SBOX[x] = (uint8_t)(affine_A(inv) ^ 0x63);
        A_INV[affine_A((uint8_t)x)] = (uint8_t)x;
    }
    if (inv_mode) {
        for (int x = 0; x < 256; ++x) TARGET_LUT[SBOX[x]] = (uint8_t)x;
    } else {
        for (int x = 0; x < 256; ++x) TARGET_LUT[x] = SBOX[x];
    }
}

// ============================================================================
// Nonlinear Skeleton Representation
// ============================================================================
struct AndGateSpec {
    uint64_t mL, mR;
    uint8_t cL, cR;
    int and_lvl;
};

struct Skeleton {
    int A = 0;
    int AD = 0;
    bool msb_first = true;
    std::vector<AndGateSpec> ands;
    uint64_t outM[8] = {};
    uint8_t outC[8] = {};
};

enum GateOp : uint8_t { OP_XOR = 0, OP_XNOR = 1, OP_AND = 2 };

struct SlpGate {
    GateOp op;
    int in1, in2;
};

struct SlpCircuit {
    int n_in = 8;
    std::vector<SlpGate> gates; // wire index 8 + i
    int out_wire[8] = {};
    int A = 0, AD = 0, G = 0, GD = 0, XX = 0, nXOR = 0, nXNOR = 0;
    bool msb_first = true;
};

static bool verify_skeleton(const Skeleton& sk) {
    for (int x = 0; x < 256; ++x) {
        uint64_t bits = 0;
        for (int i = 0; i < 8; ++i) {
            int bit = (x >> (sk.msb_first ? (7 - i) : i)) & 1;
            if (bit) bits |= (1ULL << i);
        }
        for (int k = 0; k < sk.A; ++k) {
            int vL = (popcnt64(bits & sk.ands[k].mL) ^ sk.ands[k].cL) & 1;
            int vR = (popcnt64(bits & sk.ands[k].mR) ^ sk.ands[k].cR) & 1;
            if (vL & vR) bits |= (1ULL << (8 + k));
        }
        uint8_t y = 0;
        for (int i = 0; i < 8; ++i) {
            int vi = (popcnt64(bits & sk.outM[i]) ^ sk.outC[i]) & 1;
            y |= (uint8_t)(vi << (sk.msb_first ? (7 - i) : i));
        }
        if (y != TARGET_LUT[x]) return false;
    }
    return true;
}

static bool verify_and_measure_slp(SlpCircuit& c) {
    int N = 8 + (int)c.gates.size();
    std::vector<int> d(N, 0), ad(N, 0);
    int nA = 0, nX = 0, nXN = 0;
    for (int i = 0; i < (int)c.gates.size(); ++i) {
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
    for (int i = 0; i < 8; ++i) {
        if (c.out_wire[i] < 0 || c.out_wire[i] >= N) return false;
        gd = std::max(gd, d[c.out_wire[i]]);
        mad = std::max(mad, ad[c.out_wire[i]]);
    }
    // Bit-parallel 256-input verification using uint64_t[4]!
    std::vector<uint64_t> tt0(N), tt1(N), tt2(N), tt3(N);
    for (int i = 0; i < 8; ++i) {
        int shift = c.msb_first ? (7 - i) : i;
        uint64_t v[4] = {0, 0, 0, 0};
        for (int x = 0; x < 256; ++x) {
            if ((x >> shift) & 1) v[x >> 6] |= (1ULL << (x & 63));
        }
        tt0[i] = v[0]; tt1[i] = v[1]; tt2[i] = v[2]; tt3[i] = v[3];
    }
    for (int i = 0; i < (int)c.gates.size(); ++i) {
        const auto& g = c.gates[i];
        int w = 8 + i, a = g.in1, b = g.in2;
        if (g.op == OP_XOR) {
            tt0[w] = tt0[a] ^ tt0[b]; tt1[w] = tt1[a] ^ tt1[b];
            tt2[w] = tt2[a] ^ tt2[b]; tt3[w] = tt3[a] ^ tt3[b];
        } else if (g.op == OP_XNOR) {
            tt0[w] = ~(tt0[a] ^ tt0[b]); tt1[w] = ~(tt1[a] ^ tt1[b]);
            tt2[w] = ~(tt2[a] ^ tt2[b]); tt3[w] = ~(tt3[a] ^ tt3[b]);
        } else {
            tt0[w] = tt0[a] & tt0[b]; tt1[w] = tt1[a] & tt1[b];
            tt2[w] = tt2[a] & tt2[b]; tt3[w] = tt3[a] & tt3[b];
        }
    }
    for (int x = 0; x < 256; ++x) {
        uint8_t y = 0;
        int blk = x >> 6, bit = x & 63;
        for (int i = 0; i < 8; ++i) {
            int w = c.out_wire[i];
            uint64_t word = (blk == 0 ? tt0[w] : blk == 1 ? tt1[w] : blk == 2 ? tt2[w] : tt3[w]);
            if ((word >> bit) & 1ULL) y |= (uint8_t)(1 << (c.msb_first ? (7 - i) : i));
        }
        if (y != TARGET_LUT[x]) return false;
    }
    c.A = nA; c.AD = mad; c.G = (int)c.gates.size();
    c.GD = gd; c.XX = nX + nXN; c.nXOR = nX; c.nXNOR = nXN;
    return true;
}

static bool parse_ncff_skeleton(const std::string& path, Skeleton& sk) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line;
    bool in_slp = false;
    IN_PREF = "U"; OUT_PREF = "S";
    struct RawG { std::string op, out, a, b; };
    std::vector<RawG> raw;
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
            } else if (line == "begin SLP") { in_slp = true; }
            continue;
        }
        if (line == "end SLP") break;
        if (line[0] == '%' || line[0] == '#') continue;
        std::istringstream iss(line);
        RawG g;
        if (iss >> g.op >> g.out >> g.a >> g.b) {
            if (g.op == "XOR" || g.op == "XNOR" || g.op == "AND") raw.push_back(g);
        }
    }
    std::unordered_map<std::string, std::pair<uint64_t, uint8_t>> form;
    std::unordered_map<std::string, int> adepth;
    for (int i = 0; i < 8; ++i) {
        form[IN_PREF + std::to_string(i)] = {1ULL << i, 0};
        adepth[IN_PREF + std::to_string(i)] = 0;
    }
    sk.ands.clear();
    for (const auto& g : raw) {
        auto [ma, ca] = form[g.a];
        auto [mb, cb] = form[g.b];
        int ad = std::max(adepth[g.a], adepth[g.b]) + (g.op == "AND" ? 1 : 0);
        adepth[g.out] = ad;
        if (g.op == "XOR") form[g.out] = {ma ^ mb, (uint8_t)(ca ^ cb)};
        else if (g.op == "XNOR") form[g.out] = {ma ^ mb, (uint8_t)(ca ^ cb ^ 1)};
        else {
            int idx = (int)sk.ands.size();
            sk.ands.push_back({ma, mb, ca, cb, ad});
            form[g.out] = {1ULL << (8 + idx), 0};
        }
    }
    sk.A = (int)sk.ands.size();
    sk.AD = 0;
    for (int i = 0; i < 8; ++i) {
        auto [m, c] = form[OUT_PREF + std::to_string(i)];
        sk.outM[i] = m; sk.outC[i] = c;
        sk.AD = std::max(sk.AD, adepth[OUT_PREF + std::to_string(i)]);
    }
    sk.msb_first = true;
    if (verify_skeleton(sk)) return true;
    sk.msb_first = false;
    return verify_skeleton(sk);
}

// ============================================================================
// Exact GF(2^8) Automorphisms & GL(2,F2)/Constant-Flip Gate Transforms
// ============================================================================
static Skeleton apply_automorphism(const Skeleton& sk, uint8_t c, int k) {
    uint8_t row_in[8] = {};
    uint8_t row_out[8] = {};
    uint8_t cin_byte = 0, cout_byte = 0;
    if (!IS_INV_MODE) {
        for (int i = 0; i < 8; ++i) {
            uint8_t ei = (uint8_t)(1 << (sk.msb_first ? (7 - i) : i));
            uint8_t pe = gf_mul(c, gf_frob(ei, k));
            uint8_t te = affine_A(gf_frob(gf_mul(c, A_INV[ei]), (8 - k) % 8));
            for (int j = 0; j < 8; ++j) {
                if ((pe >> (sk.msb_first ? (7 - j) : j)) & 1) row_in[j] |= (uint8_t)(1 << i);
                if ((te >> (sk.msb_first ? (7 - j) : j)) & 1) row_out[j] |= (uint8_t)(1 << i);
            }
        }
        cout_byte = (uint8_t)(affine_A(gf_frob(gf_mul(c, A_INV[0x63]), (8 - k) % 8)) ^ 0x63);
    } else {
        // InvSbox(x) = Q(InvSbox(A(P(A^-1(x ^ 0x63))) ^ 0x63))
        for (int i = 0; i < 8; ++i) {
            uint8_t ei = (uint8_t)(1 << (sk.msb_first ? (7 - i) : i));
            uint8_t pe = affine_A(gf_mul(c, gf_frob(A_INV[ei], k)));
            uint8_t te = gf_frob(gf_mul(c, ei), (8 - k) % 8);
            for (int j = 0; j < 8; ++j) {
                if ((pe >> (sk.msb_first ? (7 - j) : j)) & 1) row_in[j] |= (uint8_t)(1 << i);
                if ((te >> (sk.msb_first ? (7 - j) : j)) & 1) row_out[j] |= (uint8_t)(1 << i);
            }
        }
        cin_byte = (uint8_t)(affine_A(gf_mul(c, gf_frob(A_INV[0x63], k))) ^ 0x63);
    }

    auto map_in = [&](uint64_t m, uint8_t& cbit) -> uint64_t {
        uint64_t res = m & ~0xFFULL;
        uint64_t low = m & 0xFFULL;
        for (int j = 0; j < 8; ++j) {
            if ((low >> j) & 1ULL) {
                res ^= (uint64_t)row_in[j];
                cbit ^= (uint8_t)((cin_byte >> (sk.msb_first ? (7 - j) : j)) & 1);
            }
        }
        return res;
    };

    Skeleton ns = sk;
    for (int i = 0; i < sk.A; ++i) {
        ns.ands[i].mL = map_in(sk.ands[i].mL, ns.ands[i].cL);
        ns.ands[i].mR = map_in(sk.ands[i].mR, ns.ands[i].cR);
    }
    uint64_t mo[8]; uint8_t co[8];
    for (int i = 0; i < 8; ++i) { co[i] = sk.outC[i]; mo[i] = map_in(sk.outM[i], co[i]); }
    for (int j = 0; j < 8; ++j) {
        uint64_t m = 0;
        uint8_t cc = (uint8_t)((cout_byte >> (sk.msb_first ? (7 - j) : j)) & 1);
        for (int i = 0; i < 8; ++i) {
            if ((row_out[j] >> i) & 1) { m ^= mo[i]; cc ^= co[i]; }
        }
        ns.outM[j] = m; ns.outC[j] = cc;
    }
    return ns;
}

static bool has_forbidden_not(const Skeleton& sk) {
    for (int i = 0; i < sk.A; ++i) {
        if (sk.ands[i].mL == 0 || sk.ands[i].mR == 0) return true;
        if (popcnt64(sk.ands[i].mL) == 1 && sk.ands[i].cL) return true;
        if (popcnt64(sk.ands[i].mR) == 1 && sk.ands[i].cR) return true;
    }
    for (int i = 0; i < 8; ++i) {
        if (sk.outM[i] == 0) return true;
        if (popcnt64(sk.outM[i]) == 1 && sk.outC[i]) return true;
    }
    return false;
}

static Skeleton apply_gate_transform(const Skeleton& sk, int k, int mode) {
    Skeleton ns = sk;
    auto& g = ns.ands[k];
    uint64_t mL = g.mL, mR = g.mR, shM = 0;
    uint8_t cL = g.cL, cR = g.cR, shC = 0;
    switch (mode) {
        case 0: return ns;
        case 1: g.mL = mL ^ mR; g.cL = cL ^ cR ^ 1; break;
        case 2: g.mR = mL ^ mR; g.cR = cL ^ cR ^ 1; break;
        case 3: g.cL = cL ^ 1; shM = mR; shC = cR; break;
        case 4: g.cR = cR ^ 1; shM = mL; shC = cL; break;
        case 5: g.mL = mL ^ mR; g.cL = cL ^ cR; shM = mR; shC = cR; break;
        case 6: g.mR = mL ^ mR; g.cR = cL ^ cR; shM = mL; shC = cL; break;
        case 7: g.cL = cL ^ 1; g.cR = cR ^ 1; shM = mL ^ mR; shC = cL ^ cR ^ 1; break;
    }
    if (shM || shC) {
        uint64_t bit = 1ULL << (8 + k);
        for (int j = k + 1; j < ns.A; ++j) {
            if (ns.ands[j].mL & bit) { ns.ands[j].mL ^= shM; ns.ands[j].cL ^= shC; }
            if (ns.ands[j].mR & bit) { ns.ands[j].mR ^= shM; ns.ands[j].cR ^= shC; }
        }
        for (int o = 0; o < 8; ++o) {
            if (ns.outM[o] & bit) { ns.outM[o] ^= shM; ns.outC[o] ^= shC; }
        }
    }
    return ns;
}

// ============================================================================
// Exact Huffman Tree Depth Computation
// ============================================================================
static int huffman_depth_from_depths(const int* ds, int n) {
    if (n <= 0) return 0;
    if (n == 1) return ds[0];
    int buf[64];
    for (int i = 0; i < n; ++i) buf[i] = ds[i];
    // Simple insertion-sorted min extraction (n <= 43 is tiny!)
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

static int huffman_depth_mask(uint64_t mask, const int* wire_depths) {
    int ds[64], n = 0;
    uint64_t m = mask;
    while (m) {
        int b = ctz64(m);
        ds[n++] = wire_depths[b];
        m &= (m - 1);
    }
    return huffman_depth_from_depths(ds, n);
}

static int skeleton_tree_gd_lb(const Skeleton& sk, int* out_sum_d = nullptr, int* out_pop = nullptr) {
    int wd[64] = {};
    int pop = 0;
    for (int k = 0; k < sk.A; ++k) {
        int dL = huffman_depth_mask(sk.ands[k].mL, wd);
        int dR = huffman_depth_mask(sk.ands[k].mR, wd);
        wd[8 + k] = std::max(dL, dR) + 1;
        pop += popcnt64(sk.ands[k].mL) + popcnt64(sk.ands[k].mR);
    }
    int maxd = 0, sumd = 0;
    for (int o = 0; o < 8; ++o) {
        int d = huffman_depth_mask(sk.outM[o], wd);
        maxd = std::max(maxd, d);
        sumd += d;
        pop += popcnt64(sk.outM[o]);
    }
    if (out_sum_d) *out_sum_d = sumd;
    if (out_pop) *out_pop = pop;
    return maxd;
}

// ============================================================================
// Fast Open-Addressing Hash Table for uint64_t -> int (L2-resident)
// ============================================================================
struct FastHash64 {
    static constexpr int CAP = 131072; // power of 2, safely handles nB up to 400+
    static constexpr int MASK = CAP - 1;
    uint64_t keys[CAP];
    int vals[CAP]; // packed (i << 12) | j or depth-minimized pair
    int count = 0;

    void clear() { std::memset(keys, 0, sizeof(keys)); count = 0; }

    static inline uint32_t hash(uint64_t x) {
        x ^= x >> 33;
        x *= 0xff51afd7ed558ccdULL;
        x ^= x >> 33;
        return (uint32_t)x & MASK;
    }

    inline void insert_min_depth(uint64_t k, int val, int depth, int* val_depths) {
        if (count >= (CAP * 3) / 4) return; // hard guard against table fill
        uint32_t idx = hash(k);
        while (keys[idx] != 0) {
            if (keys[idx] == k) {
                if (depth < val_depths[idx]) { vals[idx] = val; val_depths[idx] = depth; }
                return;
            }
            idx = (idx + 1) & MASK;
        }
        keys[idx] = k;
        vals[idx] = val;
        val_depths[idx] = depth;
        ++count;
    }

    inline int find_idx(uint64_t k) const {
        uint32_t idx = hash(k);
        while (keys[idx] != 0) {
            if (keys[idx] == k) return (int)idx;
            idx = (idx + 1) & MASK;
        }
        return -1;
    }
};

// ============================================================================
// Global Causal RNBP / A1 / Depth-Bounded Linear SLP Synthesizer
// ============================================================================
struct SolverParams {
    int max_gd = 99;         // hard cap on GD (99 = unconstrained)
    int top_k = 1;           // randomized tie-break / top-K sampling
    double depth_pen = 0.0;  // soft penalty per unit depth
    double lookahead = 0.15; // weight on future-layer projected reduction
    bool use_rnbp = true;    // prefer reducing larger distances (sum d^2)
    bool layer_lock = false; // if true, finish current AND-level before starting next
    uint64_t seed = 1;
};

struct Target {
    uint64_t mask;
    uint8_t c;
    int kind; // 0 = AND L, 1 = AND R, 2 = OUT
    int owner; // gate index k or out index o
    int deadline;
    bool solved;
    int solved_wire; // index in basis B
    int dist; // rep.size() - 1
    int rep[48];
    int rep_len;
};

// Compute exact GUARANTEED-FEASIBLE per-target deadlines given max_gd!
static bool compute_deadlines(const Skeleton& sk, int max_gd,
                              std::vector<int>& dl_L, std::vector<int>& dl_R, int dl_out[8]) {
    int wd_safe[64] = {};
    for (int k = 0; k < sk.A; ++k) {
        int dL = huffman_depth_mask(sk.ands[k].mL, wd_safe);
        int dR = huffman_depth_mask(sk.ands[k].mR, wd_safe);
        wd_safe[8 + k] = std::max(dL, dR) + 1;
    }
    int lb = 0;
    for (int o = 0; o < 8; ++o) lb = std::max(lb, huffman_depth_mask(sk.outM[o], wd_safe));
    if (lb > max_gd) return false;

    for (int o = 0; o < 8; ++o) dl_out[o] = max_gd;

    // Sequentially relax wd_safe[8+k] upward ONLY while ALL consumers simultaneously stay <= their deadlines!
    // Because wd_safe is never restored on success, all deadlines are 100% simultaneously feasible!
    for (int k = sk.A - 1; k >= 0; --k) {
        uint64_t bit = 1ULL << (8 + k);
        while (wd_safe[8 + k] < max_gd) {
            int cand = wd_safe[8 + k] + 1;
            wd_safe[8 + k] = cand;
            bool ok = true;
            for (int o = 0; o < 8; ++o) {
                if ((sk.outM[o] & bit) && huffman_depth_mask(sk.outM[o], wd_safe) > dl_out[o]) {
                    ok = false; break;
                }
            }
            if (ok) {
                for (int j = k + 1; j < sk.A; ++j) {
                    int dj = wd_safe[8 + j] - 1;
                    if ((sk.ands[j].mL & bit) && huffman_depth_mask(sk.ands[j].mL, wd_safe) > dj) {
                        ok = false; break;
                    }
                    if ((sk.ands[j].mR & bit) && huffman_depth_mask(sk.ands[j].mR, wd_safe) > dj) {
                        ok = false; break;
                    }
                }
            }
            if (!ok) {
                wd_safe[8 + k] = cand - 1;
                break;
            }
        }
    }

    dl_L.assign(sk.A, max_gd);
    dl_R.assign(sk.A, max_gd);
    for (int k = 0; k < sk.A; ++k) {
        dl_L[k] = wd_safe[8 + k] - 1;
        dl_R[k] = wd_safe[8 + k] - 1;
    }
    return true;
}

static bool synthesize_slp(const Skeleton& sk, const SolverParams& params, SlpCircuit& out_circ) {
    std::vector<int> dl_L, dl_R;
    int dl_out[8];
    if (!compute_deadlines(sk, params.max_gd, dl_L, dl_R, dl_out)) return false;

    std::mt19937_64 rng(params.seed);

    // Basis B: each entry is a synthesized linear wire (or raw U_i / a_k)
    struct BasisWire {
        uint64_t mask;
        int depth;
        int adepth;
        bool is_raw; // true for U0..U7 or a_k
        int raw_id;  // 0..7 for U, 8+k for a_k
        int p1, p2;  // parent indices in B if !is_raw
    };
    std::vector<BasisWire> B;
    B.reserve(256);

    // Map mask -> best (min-depth) index in B
    std::unordered_map<uint64_t, int> in_B;
    in_B.reserve(512);

    // Fast pair hash table: (B[i].mask ^ B[j].mask) -> min-depth pair (i, j)
    // Allocate on heap/thread_local to avoid stack overflow!
    thread_local FastHash64 pair_ht;
    thread_local int pair_depths[FastHash64::CAP];
    pair_ht.clear();

    auto add_basis_wire = [&](const BasisWire& bw) -> int {
        int idx = (int)B.size();
        B.push_back(bw);
        auto it = in_B.find(bw.mask);
        if (it == in_B.end() || bw.depth < B[it->second].depth) {
            in_B[bw.mask] = idx;
        }
        // Insert all pairs (i, idx) into pair_ht
        for (int i = 0; i < idx; ++i) {
            uint64_t pm = B[i].mask ^ bw.mask;
            if (pm == 0) continue;
            int pd = std::max(B[i].depth, bw.depth) + 1;
            if (pd <= params.max_gd) {
                pair_ht.insert_min_depth(pm, (i << 12) | idx, pd, pair_depths);
            }
        }
        return idx;
    };

    // Add U0..U7
    for (int i = 0; i < 8; ++i) {
        add_basis_wire({1ULL << i, 0, 0, true, i, -1, -1});
    }
    uint64_t avail_mask = 0xFFULL;
    std::vector<bool> and_emitted(sk.A, false);
    std::vector<int> and_bidx(sk.A, -1);

    // Build list of ALL targets (AND inputs + 8 outputs)
    std::vector<Target> targets;
    targets.reserve(2 * sk.A + 8);
    auto init_rep = [&](Target& t) {
        t.rep_len = 0;
        uint64_t m = t.mask;
        while (m) {
            int b = ctz64(m);
            m &= (m - 1);
            // map raw bit b to its basis index (if available)
            if (b < 8) t.rep[t.rep_len++] = b;
            else t.rep[t.rep_len++] = and_bidx[b - 8];
        }
        t.dist = t.rep_len - 1;
    };

    for (int k = 0; k < sk.A; ++k) {
        Target tL{sk.ands[k].mL, sk.ands[k].cL, 0, k, dl_L[k], false, -1, 0, {}, 0};
        Target tR{sk.ands[k].mR, sk.ands[k].cR, 1, k, dl_R[k], false, -1, 0, {}, 0};
        targets.push_back(tL);
        targets.push_back(tR);
    }
    for (int o = 0; o < 8; ++o) {
        Target tO{sk.outM[o], sk.outC[o], 2, o, dl_out[o], false, -1, 0, {}, 0};
        targets.push_back(tO);
    }

    auto rep_depth_ok = [&](const int* rep, int len, int dl) -> bool {
        if (dl >= 90) return true;
        int ds[48];
        for (int i = 0; i < len; ++i) ds[i] = B[rep[i]].depth;
        return huffman_depth_from_depths(ds, len) <= dl;
    };

    // Helper: try to improve target t using a newly added basis index `widx` (or check from scratch)
    // Returns new dist (<= t.dist) and optionally writes new_rep
    auto eval_with_cand = [&](const Target& t, uint64_t wmask, int wdepth, int widx_placeholder,
                              int* out_rep, int* out_len) -> int {
        int cur_d = t.dist;
        // 1. Exact match -> dist = 0
        if (wmask == t.mask && wdepth <= t.deadline) {
            if (out_rep) { out_rep[0] = widx_placeholder; *out_len = 1; }
            return 0;
        }
        // 2. dist >= 2 -> check if (t.mask ^ wmask) in B -> dist = 1
        if (cur_d >= 2 && wdepth <= t.deadline - 1) {
            uint64_t rem = t.mask ^ wmask;
            auto it = in_B.find(rem);
            if (it != in_B.end() && B[it->second].depth <= t.deadline - 1) {
                if (out_rep) { out_rep[0] = widx_placeholder; out_rep[1] = it->second; *out_len = 2; }
                return 1;
            }
        }
        // 3. dist >= 3 -> check if (t.mask ^ wmask) in pair_ht -> dist = 2
        if (cur_d >= 3 && wdepth <= t.deadline - 1) {
            uint64_t rem = t.mask ^ wmask;
            int pi = pair_ht.find_idx(rem);
            if (pi >= 0) {
                int packed = pair_ht.vals[pi];
                int a = packed >> 12, b = packed & 0xFFF;
                int tmp[3] = {widx_placeholder, a, b};
                int ds[3] = {wdepth, B[a].depth, B[b].depth};
                if (huffman_depth_from_depths(ds, 3) <= t.deadline) {
                    if (out_rep) { out_rep[0] = tmp[0]; out_rep[1] = tmp[1]; out_rep[2] = tmp[2]; *out_len = 3; }
                    return 2;
                }
            }
        }
        // 4. Direct 2-to-1 subset substitution inside t.rep (fast O(rep_len^2) inside inner loop!)
        if (cur_d >= 2 && wdepth <= t.deadline - 1) {
            for (int i = 0; i < t.rep_len; ++i) {
                uint64_t need = wmask ^ B[t.rep[i]].mask;
                for (int j = i + 1; j < t.rep_len; ++j) {
                    if (B[t.rep[j]].mask == need) {
                        int tmp[48], tl = 0, ds[48];
                        for (int q = 0; q < t.rep_len; ++q) {
                            if (q == i || q == j) continue;
                            tmp[tl] = t.rep[q]; ds[tl] = B[t.rep[q]].depth; ++tl;
                        }
                        tmp[tl] = widx_placeholder; ds[tl] = wdepth; ++tl;
                        if (huffman_depth_from_depths(ds, tl) <= t.deadline) {
                            if (out_rep) { std::memcpy(out_rep, tmp, tl * sizeof(int)); *out_len = tl; }
                            return tl - 1;
                        }
                    }
                }
            }
        }
        return cur_d;
    };

    // Arbitrary-weight greedy covering of t.mask using ALL existing wires in B!
    auto greedy_cover_target = [&](Target& t) {
        if (t.solved || t.dist <= 2) return;
        uint64_t rem = t.mask;
        int tmp[48], tl = 0, ds[48];
        int nB = (int)B.size();
        while (rem && tl < 40) {
            int rem_pop = popcnt64(rem);
            if (rem_pop <= 1) break;
            // Check if rem is directly in B!
            auto it = in_B.find(rem);
            if (it != in_B.end() && B[it->second].depth <= t.deadline - (tl > 0 ? 1 : 0)) {
                tmp[tl] = it->second; ds[tl] = B[it->second].depth; ++tl;
                rem = 0;
                break;
            }
            // Check if rem is in pair_ht!
            int pi = pair_ht.find_idx(rem);
            if (pi >= 0 && pair_depths[pi] <= t.deadline) {
                int a = pair_ht.vals[pi] >> 12, b = pair_ht.vals[pi] & 0xFFF;
                tmp[tl] = a; ds[tl] = B[a].depth; ++tl;
                tmp[tl] = b; ds[tl] = B[b].depth; ++tl;
                rem = 0;
                break;
            }
            int best_b = -1, best_drop = 1, best_d = 999;
            for (int b = 8; b < nB; ++b) {
                if (B[b].is_raw || B[b].depth > t.deadline - 1) continue;
                int np = popcnt64(rem ^ B[b].mask);
                int drop = rem_pop - np;
                if (drop > best_drop || (drop == best_drop && drop >= 2 && B[b].depth < best_d)) {
                    best_drop = drop; best_b = b; best_d = B[b].depth;
                }
            }
            if (best_b < 0) break;
            tmp[tl] = best_b; ds[tl] = B[best_b].depth; ++tl;
            rem ^= B[best_b].mask;
        }
        while (rem && tl < 46) {
            int b = ctz64(rem);
            rem &= (rem - 1);
            int bi = (b < 8) ? b : and_bidx[b - 8];
            if (bi < 0) return;
            tmp[tl] = bi; ds[tl] = B[bi].depth; ++tl;
        }
        if (rem == 0 && tl < t.rep_len && huffman_depth_from_depths(ds, tl) <= t.deadline) {
            t.rep_len = tl;
            t.dist = tl - 1;
            std::memcpy(t.rep, tmp, tl * sizeof(int));
        }
    };

    // Extra deep check (up to dist 4->3 + greedy cover) called ONLY when committing a new wire to B
    auto deep_refresh_target = [&](Target& t, int widx) {
        int tmp[48], tl = 0;
        int nd = eval_with_cand(t, B[widx].mask, B[widx].depth, widx, tmp, &tl);
        if (nd < t.dist) {
            t.dist = nd;
            t.rep_len = tl;
            std::memcpy(t.rep, tmp, tl * sizeof(int));
        }
        if (t.dist >= 3) greedy_cover_target(t);
        if (t.dist >= 4 && B[widx].depth <= t.deadline - 1) {
            uint64_t rem1 = t.mask ^ B[widx].mask;
            int nB = (int)B.size();
            for (int b = 0; b < nB; ++b) {
                if (b == widx || B[b].depth > t.deadline - 1) continue;
                int pi = pair_ht.find_idx(rem1 ^ B[b].mask);
                if (pi >= 0) {
                    int packed = pair_ht.vals[pi];
                    int i = packed >> 12, j = packed & 0xFFF;
                    if (i == widx || j == widx || i == b || j == b) continue;
                    int ds[4] = {B[widx].depth, B[b].depth, B[i].depth, B[j].depth};
                    if (huffman_depth_from_depths(ds, 4) <= t.deadline) {
                        t.dist = 3;
                        t.rep_len = 4;
                        t.rep[0] = widx; t.rep[1] = b; t.rep[2] = i; t.rep[3] = j;
                        break;
                    }
                }
            }
        }
    };

    // Activate all currently causally-available targets & emit ready AND gates
    auto unlock_and_activate = [&]() {
        bool progress = true;
        while (progress) {
            progress = false;
            // First check all newly available targets
            for (auto& t : targets) {
                if (t.solved) continue;
                if ((t.mask & avail_mask) != t.mask) continue;
                if (t.rep_len == 0) {
                    init_rep(t);
                    // Also check if already in B or pair_ht!
                    auto it = in_B.find(t.mask);
                    if (it != in_B.end() && B[it->second].depth <= t.deadline) {
                        t.solved = true; t.solved_wire = it->second; t.dist = 0;
                        t.rep[0] = it->second; t.rep_len = 1;
                        progress = true;
                        continue;
                    }
                    int pi = pair_ht.find_idx(t.mask);
                    if (pi >= 0 && pair_depths[pi] <= t.deadline) {
                        int packed = pair_ht.vals[pi];
                        t.rep[0] = packed >> 12; t.rep[1] = packed & 0xFFF;
                        t.rep_len = 2; t.dist = 1;
                    } else {
                        // Refresh against all existing B wires
                        for (int bi = 8; bi < (int)B.size(); ++bi) deep_refresh_target(t, bi);
                    }
                } else {
                    auto it = in_B.find(t.mask);
                    if (it != in_B.end() && B[it->second].depth <= t.deadline) {
                        t.solved = true; t.solved_wire = it->second; t.dist = 0;
                        t.rep[0] = it->second; t.rep_len = 1;
                        progress = true;
                    }
                }
            }
            // Emit any AND gate whose L and R targets are both solved!
            for (int k = 0; k < sk.A; ++k) {
                if (and_emitted[k]) continue;
                const auto& tL = targets[2 * k];
                const auto& tR = targets[2 * k + 1];
                if (tL.solved && tR.solved) {
                    int d = std::max(B[tL.solved_wire].depth, B[tR.solved_wire].depth) + 1;
                    int ad = std::max(B[tL.solved_wire].adepth, B[tR.solved_wire].adepth) + 1;
                    int bidx = add_basis_wire({1ULL << (8 + k), d, ad, true, 8 + k, tL.solved_wire, tR.solved_wire});
                    and_emitted[k] = true;
                    and_bidx[k] = bidx;
                    avail_mask |= (1ULL << (8 + k));
                    progress = true;
                }
            }
        }
    };

    unlock_and_activate();

    // Main Global BP-XOR Loop
    int safety_steps = 0;
    while (true) {
        // Check if all targets solved
        std::vector<int> active;
        int min_active_lvl = 999;
        for (int ti = 0; ti < (int)targets.size(); ++ti) {
            const auto& t = targets[ti];
            if (t.solved) continue;
            if ((t.mask & avail_mask) == t.mask) {
                active.push_back(ti);
                int lvl = (t.kind < 2) ? sk.ands[t.owner].and_lvl : (sk.AD + 1);
                min_active_lvl = std::min(min_active_lvl, lvl);
            }
        }
        if (active.empty()) break;
        if (++safety_steps > 320) return false;

        if (params.layer_lock) {
            std::vector<int> filt;
            for (int ti : active) {
                int lvl = (targets[ti].kind < 2) ? sk.ands[targets[ti].owner].and_lvl : (sk.AD + 1);
                if (lvl == min_active_lvl) filt.push_back(ti);
            }
            active.swap(filt);
        }

        // Step 1: Check if ANY active target has dist == 1 (1-gate direct completion!)
        struct Cand {
            int i, j;
            uint64_t mask;
            int depth;
            double score;
        };
        std::vector<Cand> direct_cands;
        for (int ti : active) {
            const auto& t = targets[ti];
            if (t.dist == 1) {
                // Find the lowest-depth valid pair (i, j) in B with B[i]^B[j] == t.mask
                int bi = t.rep[0], bj = t.rep[1];
                int d = std::max(B[bi].depth, B[bj].depth) + 1;
                if (d > t.deadline) {
                    // Search pair_ht for a lower-depth pair
                    int pi = pair_ht.find_idx(t.mask);
                    if (pi >= 0 && pair_depths[pi] <= t.deadline) {
                        bi = pair_ht.vals[pi] >> 12;
                        bj = pair_ht.vals[pi] & 0xFFF;
                        d = pair_depths[pi];
                    } else continue;
                }
                // Score this direct completion by how many OTHER active targets it also helps (A1/A2!)
                double sc = 100.0;
                for (int tj : active) {
                    if (tj == ti) continue;
                    int nd = eval_with_cand(targets[tj], t.mask, d, -1, nullptr, nullptr);
                    if (nd < targets[tj].dist) sc += 10.0 * (targets[tj].dist - nd);
                }
                sc -= params.depth_pen * d;
                // Prefer targets with tighter slack (deadline - d)
                sc -= 0.05 * (t.deadline - d);
                direct_cands.push_back({bi, bj, t.mask, d, sc});
            }
        }

        int chosen_i = -1, chosen_j = -1;
        uint64_t chosen_mask = 0;
        int chosen_depth = 0;

        if (!direct_cands.empty()) {
            // Deduplicate by mask & pick best (or top-K randomized)
            std::sort(direct_cands.begin(), direct_cands.end(),
                      [](const Cand& a, const Cand& b) { return a.score > b.score; });
            int k_lim = std::min((int)direct_cands.size(), std::max(1, params.top_k));
            // Only randomize among ties within 0.5 of best
            int k_eff = 1;
            while (k_eff < k_lim && direct_cands[k_eff].score >= direct_cands[0].score - 0.5) ++k_eff;
            int pick = (k_eff == 1) ? 0 : (int)(rng() % k_eff);
            chosen_i = direct_cands[pick].i;
            chosen_j = direct_cands[pick].j;
            chosen_mask = direct_cands[pick].mask;
            chosen_depth = direct_cands[pick].depth;
        } else {
            // Step 2: Evaluate candidate pairs B[i] ^ B[j] across active targets!
            // Precompute projected future targets for lookahead bonus
            uint64_t fut_masks[72];
            int n_fut = 0;
            if (params.lookahead > 0.0) {
                for (const auto& t : targets) {
                    if (t.solved) continue;
                    if ((t.mask & avail_mask) != t.mask) {
                        uint64_t pm = t.mask & avail_mask;
                        if (popcnt64(pm) >= 2) fut_masks[n_fut++] = pm;
                    }
                }
            }

            // Collect candidate pairs: to stay blazing fast, consider ALL pairs (i, j)
            // that appear together in at least one active target's rep, PLUS all pairs in B if |B| <= 90,
            // or pairs up to max useful deadline!
            int nB = (int)B.size();
            int max_act_dl = 0;
            for (int ti : active) max_act_dl = std::max(max_act_dl, targets[ti].deadline - 1);

            std::vector<Cand> cands;
            cands.reserve(256);
            double best_sc = -1e18;

            // Deduplicate candidate masks using a tiny open hash or sorting?
            // Notice: for a given mask wmask, we only care about the MINIMUM-depth pair (i, j)!
            // And pair_ht ALREADY stores every unique mask in B^B with its minimum-depth pair!!
            // Wait: iterating all occupied entries of pair_ht? Better: maintain a compact list of unique pair masks?
            // Even simpler: loop i < j where B[i].depth < max_act_dl && B[j].depth < max_act_dl!
            // With nB <= 110, nB*(nB-1)/2 <= 6,000, and skipping masks already in B (at <= depth) makes it ~4,000!
            for (int i = 0; i < nB; ++i) {
                if (B[i].depth >= max_act_dl) continue;
                for (int j = i + 1; j < nB; ++j) {
                    if (B[j].depth >= max_act_dl) continue;
                    uint64_t wm = B[i].mask ^ B[j].mask;
                    if (wm == 0) continue;
                    int wd = std::max(B[i].depth, B[j].depth) + 1;
                    auto it = in_B.find(wm);
                    if (it != in_B.end() && B[it->second].depth <= wd) continue;
                    // Only evaluate the min-depth representative of wm from pair_ht!
                    int pi = pair_ht.find_idx(wm);
                    if (pi >= 0 && pair_ht.vals[pi] != ((i << 12) | j)) continue;

                    int tot_gain = 0;
                    double sq_gain = 0.0;
                    for (int ti : active) {
                        const auto& t = targets[ti];
                        if (wd > t.deadline - 1) continue;
                        int nd = eval_with_cand(t, wm, wd, -1, nullptr, nullptr);
                        if (nd < t.dist) {
                            int g = t.dist - nd;
                            tot_gain += g;
                            if (params.use_rnbp) {
                                // Reward reducing larger distances (RNBP: minimize sum d^2)
                                sq_gain += (double)(t.dist * t.dist - nd * nd);
                            }
                        }
                    }
                    if (tot_gain == 0) continue;

                    double sc = (double)tot_gain * 100.0 + sq_gain * 2.0 - params.depth_pen * wd;
                    if (params.lookahead > 0.0 && n_fut > 0) {
                        int fut_hit = 0;
                        for (int fi = 0; fi < n_fut; ++fi) {
                            if ((fut_masks[fi] & wm) == wm) ++fut_hit;
                        }
                        sc += params.lookahead * fut_hit;
                    }
                    if (sc > best_sc - 50.0) {
                        if (sc > best_sc) best_sc = sc;
                        cands.push_back({i, j, wm, wd, sc});
                    }
                }
            }

            if (cands.empty()) {
                // Fallback: merge the two lowest-depth wires inside the first active target's rep!
                const auto& t = targets[active[0]];
                int a = 0, b = 1;
                if (B[t.rep[b]].depth < B[t.rep[a]].depth) std::swap(a, b);
                for (int q = 2; q < t.rep_len; ++q) {
                    if (B[t.rep[q]].depth < B[t.rep[a]].depth) { b = a; a = q; }
                    else if (B[t.rep[q]].depth < B[t.rep[b]].depth) { b = q; }
                }
                chosen_i = t.rep[a];
                chosen_j = t.rep[b];
                chosen_mask = B[chosen_i].mask ^ B[chosen_j].mask;
                chosen_depth = std::max(B[chosen_i].depth, B[chosen_j].depth) + 1;
            } else {
                std::sort(cands.begin(), cands.end(),
                          [](const Cand& a, const Cand& b) { return a.score > b.score; });
                int k_lim = std::min((int)cands.size(), std::max(1, params.top_k));
                int k_eff = 1;
                double tol = (params.top_k > 1) ? 15.0 : 0.01;
                while (k_eff < k_lim && cands[k_eff].score >= cands[0].score - tol) ++k_eff;
                int pick = (k_eff == 1) ? 0 : (int)(rng() % k_eff);
                chosen_i = cands[pick].i;
                chosen_j = cands[pick].j;
                chosen_mask = cands[pick].mask;
                chosen_depth = cands[pick].depth;
            }
        }

        int ad = std::max(B[chosen_i].adepth, B[chosen_j].adepth);
        int new_idx = add_basis_wire({chosen_mask, chosen_depth, ad, false, -1, chosen_i, chosen_j});

        // Refresh all active targets against new_idx
        for (int ti : active) {
            deep_refresh_target(targets[ti], new_idx);
        }
        unlock_and_activate();
    }

    // Check all targets solved
    for (const auto& t : targets) if (!t.solved) return false;

    // ========================================================================
    // Emit Dead-Wire-Eliminated Exact {AND, XOR, XNOR} Circuit with Polarity!
    // ========================================================================
    int nB = (int)B.size();
    // Mark live basis wires reachable from outputs
    std::vector<bool> live(nB, false);
    std::function<void(int)> mark_live = [&](int bi) {
        if (bi < 0 || live[bi]) return;
        live[bi] = true;
        if (B[bi].p1 >= 0) mark_live(B[bi].p1);
        if (B[bi].p2 >= 0) mark_live(B[bi].p2);
    };
    for (int o = 0; o < 8; ++o) mark_live(targets[2 * sk.A + o].solved_wire);

    // Collect required polarities for every live basis wire used directly by AND or OUT
    // req_pol[bi] bitmask: bit 0 = needs pol 0, bit 1 = needs pol 1
    std::vector<uint8_t> req_pol(nB, 0);
    for (int k = 0; k < sk.A; ++k) {
        if (!live[and_bidx[k]]) continue;
        req_pol[targets[2 * k].solved_wire] |= (uint8_t)(1 << sk.ands[k].cL);
        req_pol[targets[2 * k + 1].solved_wire] |= (uint8_t)(1 << sk.ands[k].cR);
    }
    for (int o = 0; o < 8; ++o) {
        req_pol[targets[2 * sk.A + o].solved_wire] |= (uint8_t)(1 << sk.outC[o]);
    }

    // Map (bi, desired_pol) -> SLP wire index (0..7 for U, 8+g for gates)
    // Primary wire for bi has polarity: if req_pol == 2 -> pol 1, else pol 0!
    // If req_pol == 3 (both 0 and 1 needed!), emit a twin gate with opposite op!
    std::vector<int> slp_w0(nB, -1), slp_w1(nB, -1);
    std::vector<uint8_t> slp_pol; // actual polarity of each SLP wire
    slp_pol.assign(8, 0);
    for (int i = 0; i < 8; ++i) slp_w0[i] = i;

    out_circ.gates.clear();
    out_circ.msb_first = sk.msb_first;

    for (int bi = 8; bi < nB; ++bi) {
        if (!live[bi]) continue;
        if (B[bi].is_raw) {
            // AND gate k = B[bi].raw_id - 8
            int k = B[bi].raw_id - 8;
            int bL = targets[2 * k].solved_wire;
            int bR = targets[2 * k + 1].solved_wire;
            int wL = (sk.ands[k].cL == 0) ? slp_w0[bL] : slp_w1[bL];
            int wR = (sk.ands[k].cR == 0) ? slp_w0[bR] : slp_w1[bR];
            if (wL < 0 || wR < 0) return false; // forbidden raw NOT
            int w = 8 + (int)out_circ.gates.size();
            out_circ.gates.push_back({OP_AND, wL, wR});
            slp_pol.push_back(0);
            slp_w0[bi] = w;
        } else {
            // Linear gate: parents p1, p2 (use whichever polarity exists for each parent!)
            int p1 = B[bi].p1, p2 = B[bi].p2;
            int u = (slp_w0[p1] >= 0) ? slp_w0[p1] : slp_w1[p1];
            int v = (slp_w0[p2] >= 0) ? slp_w0[p2] : slp_w1[p2];
            if (u < 0 || v < 0) return false;
            uint8_t base_p = slp_pol[u] ^ slp_pol[v];
            uint8_t rp = req_pol[bi];
            bool emit0 = (rp == 0) || (rp & 1);
            bool emit1 = (rp & 2) != 0;
            if (emit0) {
                int w = 8 + (int)out_circ.gates.size();
                out_circ.gates.push_back({base_p == 0 ? OP_XOR : OP_XNOR, u, v});
                slp_pol.push_back(0);
                slp_w0[bi] = w;
            }
            if (emit1) {
                int w = 8 + (int)out_circ.gates.size();
                out_circ.gates.push_back({base_p == 1 ? OP_XOR : OP_XNOR, u, v});
                slp_pol.push_back(1);
                slp_w1[bi] = w;
            }
        }
    }

    for (int o = 0; o < 8; ++o) {
        int bo = targets[2 * sk.A + o].solved_wire;
        int w = (sk.outC[o] == 0) ? slp_w0[bo] : slp_w1[bo];
        if (w < 0) return false;
        out_circ.out_wire[o] = w;
    }

    return verify_and_measure_slp(out_circ);
}

// ============================================================================
// NCFF-0.1-2026 Exporter
// ============================================================================
static void export_ncff(const SlpCircuit& c, const std::string& out_path, const std::string& cname) {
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
// Multi-Threaded Record Hunter
// ============================================================================
int main(int argc, char** argv) {
    std::string in_path = (argc >= 2) ? argv[1] : "search/nist_cache/aes-sbox-a28-ad5-g128-gd20-xx100-27.circ.txt";
    std::string tag = (argc >= 3) ? argv[2] : "a28_ad5";
    int max_gd_target = (argc >= 4) ? std::atoi(argv[3]) : 99;
    int budget_sec = (argc >= 5) ? std::atoi(argv[4]) : 30;
    int n_threads = (argc >= 6) ? std::atoi(argv[5]) : (int)std::thread::hardware_concurrency();
    bool inv_mode = (in_path.find("invsbox") != std::string::npos);
    init_aes(inv_mode);
    if (n_threads < 1) n_threads = 1;

    Skeleton base_sk;
    if (!parse_ncff_skeleton(in_path, base_sk)) {
        std::cerr << "ERROR: failed to parse/verify " << in_path << "\n";
        return 1;
    }
    int base_sumd = 0, base_pop = 0;
    int base_lb = skeleton_tree_gd_lb(base_sk, &base_sumd, &base_pop);
    std::cout << "[LOAD] " << in_path << " | A=" << base_sk.A << " AD=" << base_sk.AD
              << " | tree_GD_LB=" << base_lb << " pop=" << base_pop
              << " | target_max_gd=" << max_gd_target << " | threads=" << n_threads
              << " | budget=" << budget_sec << "s\n" << std::flush;

    // Step 1: Collect top GF(2^8) automorphisms ranked by (feasible for max_gd, pop, tree_GD_LB)
    struct AutoEntry {
        uint8_t c;
        int k;
        int lb;
        int sumd;
        int pop;
    };
    std::vector<AutoEntry> autos;
    autos.reserve(2040);
    for (int c = 1; c < 256; ++c) {
        for (int k = 0; k < 8; ++k) {
            Skeleton ns = apply_automorphism(base_sk, (uint8_t)c, k);
            if (has_forbidden_not(ns)) continue;
            int sd = 0, pp = 0;
            int lb = skeleton_tree_gd_lb(ns, &sd, &pp);
            if (lb <= max_gd_target) {
                autos.push_back({(uint8_t)c, k, lb, sd, pp});
            }
        }
    }
    if (autos.empty()) {
        std::cout << "[INFO] No automorphism has tree_GD_LB <= " << max_gd_target << " directly; seeding with min-LB!\n";
        for (int c = 1; c < 256; ++c) {
            for (int k = 0; k < 8; ++k) {
                Skeleton ns = apply_automorphism(base_sk, (uint8_t)c, k);
                if (has_forbidden_not(ns)) continue;
                int sd = 0, pp = 0;
                int lb = skeleton_tree_gd_lb(ns, &sd, &pp);
                autos.push_back({(uint8_t)c, k, lb, sd, pp});
            }
        }
    }
    std::sort(autos.begin(), autos.end(), [&](const AutoEntry& a, const AutoEntry& b) {
        if (max_gd_target <= 16) {
            if (a.lb != b.lb) return a.lb < b.lb;
            if (a.sumd != b.sumd) return a.sumd < b.sumd;
            return a.pop < b.pop;
        }
        return a.pop < b.pop;
    });

    // Build seed pool: identity + top 24 automorphisms + S3-hill-climbed variants!
    std::vector<Skeleton> seeds;
    seeds.push_back(base_sk);
    int n_take = std::min((int)autos.size(), 24);
    for (int i = 0; i < n_take; ++i) {
        Skeleton ns = apply_automorphism(base_sk, autos[i].c, autos[i].k);
        seeds.push_back(ns);
        // Also add an S3+const hill-climbed variant for min pop / min LB!
        Skeleton hc = ns;
        int cur_sd, cur_pop;
        int cur_lb = skeleton_tree_gd_lb(hc, &cur_sd, &cur_pop);
        for (int round = 0; round < 4; ++round) {
            bool imp = false;
            for (int g = 0; g < hc.A; ++g) {
                int best_m = 0;
                int b_lb = cur_lb, b_sd = cur_sd, b_pop = cur_pop;
                Skeleton b_sk = hc;
                for (int m = 1; m <= 7; ++m) {
                    Skeleton cand = apply_gate_transform(hc, g, m);
                    if (has_forbidden_not(cand)) continue;
                    int sd, pp, lb = skeleton_tree_gd_lb(cand, &sd, &pp);
                    bool better = (max_gd_target <= 16)
                        ? (std::tie(lb, sd, pp) < std::tie(b_lb, b_sd, b_pop))
                        : (std::tie(pp, lb, sd) < std::tie(b_pop, b_lb, b_sd));
                    if (better) { b_lb = lb; b_sd = sd; b_pop = pp; b_sk = cand; best_m = m; }
                }
                if (best_m != 0) { hc = b_sk; cur_lb = b_lb; cur_sd = b_sd; cur_pop = b_pop; imp = true; }
            }
            if (!imp) break;
        }
        if (verify_skeleton(hc)) seeds.push_back(hc);
    }
    std::cout << "[SEEDS] Prepared " << seeds.size() << " verified skeletons (best auto pop="
              << autos[0].pop << ", LB=" << autos[0].lb << "). Launching " << n_threads << " workers...\n" << std::flush;

    // Shared Pareto front: best G for each GD!
    std::mutex mtx;
    std::map<int, SlpCircuit> pareto; // GD -> best SlpCircuit
    std::atomic<uint64_t> total_trials{0};
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ ((uint64_t)(tid + 1) * 0xBF58476D1CE4E5B9ULL));
        // Local S3 SA state per thread
        Skeleton cur_sk = seeds[tid % seeds.size()];
        int cur_best_G = 9999;

        while (true) {
            auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (elapsed >= budget_sec) break;

            // Every 8 trials, either pick a seed or apply 1-3 random S3/const gate transforms!
            Skeleton sk = cur_sk;
            uint64_t r = rng();
            if ((r & 7) == 0) {
                sk = seeds[rng() % seeds.size()];
                cur_sk = sk;
                cur_best_G = 9999;
            } else if ((r & 3) != 0) {
                int n_mut = 1 + (int)(rng() % 3);
                for (int mm = 0; mm < n_mut; ++mm) {
                    int g = (int)(rng() % sk.A);
                    int mode = 1 + (int)(rng() % 7);
                    Skeleton cand = apply_gate_transform(sk, g, mode);
                    if (!has_forbidden_not(cand)) sk = cand;
                }
            }

            SolverParams p;
            p.max_gd = max_gd_target;
            int tk_opts[5] = {1, 2, 3, 4, 6};
            p.top_k = tk_opts[rng() % 5];
            double dp_opts[5] = {0.0, 0.2, 1.0, 3.0, 8.0};
            p.depth_pen = dp_opts[rng() % 5];
            double la_opts[4] = {0.0, 0.1, 0.3, 0.6};
            p.lookahead = la_opts[rng() % 4];
            p.use_rnbp = (rng() % 4) != 0;
            p.layer_lock = (rng() % 5) == 0;
            p.seed = rng();

            SlpCircuit circ;
            bool ok = synthesize_slp(sk, p, circ);
            total_trials.fetch_add(1, std::memory_order_relaxed);
            if (!ok) continue;

            if (circ.G <= cur_best_G) {
                cur_best_G = circ.G;
                cur_sk = sk;
            }

            // Check if strictly improves Pareto front (lower G at this GD, or new lower GD!)
            std::lock_guard<std::mutex> lk(mtx);
            bool dominated = false;
            for (const auto& [gd, bestc] : pareto) {
                if (gd <= circ.GD && bestc.G <= circ.G) { dominated = true; break; }
            }
            if (!dominated) {
                // Remove entries now dominated by circ
                for (auto it = pareto.begin(); it != pareto.end(); ) {
                    if (it->first >= circ.GD && it->second.G >= circ.G) it = pareto.erase(it);
                    else ++it;
                }
                pareto[circ.GD] = circ;
                std::string cname = "aes-sbox-a" + std::to_string(circ.A) + "-ad" + std::to_string(circ.AD)
                    + "-g" + std::to_string(circ.G) + "-gd" + std::to_string(circ.GD)
                    + "-xx" + std::to_string(circ.XX) + "-" + std::to_string(circ.nXNOR);
                std::string fname = "search/nist_cache/opt_" + tag + "_" + cname + ".circ.txt";
                export_ncff(circ, fname, cname);
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::cout << "  [NEW PARETO @ " << std::fixed << std::setprecision(1) << el << "s | trials="
                          << total_trials.load() << "] A=" << circ.A << " AD=" << circ.AD
                          << " G=" << circ.G << " GD=" << circ.GD
                          << " XX=" << circ.XX << " (X=" << circ.nXOR << ", XN=" << circ.nXNOR
                          << ") -> " << fname << "\n" << std::flush;
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    std::cout << "\n=== FINAL PARETO FRONT (" << tag << ", " << total_trials.load() << " trials) ===\n";
    for (const auto& [gd, c] : pareto) {
        std::cout << "  A=" << c.A << " AD=" << c.AD << " G=" << c.G << " GD=" << c.GD
                  << " XX=" << c.XX << " (X=" << c.nXOR << ", XN=" << c.nXNOR << ")\n";
    }
    return 0;
}
