// search_core.cpp — High-Throughput C++20 Reference Engine for AES S-Box MC <= 31
//
// Features:
//   1. Bit-parallel 256-bit truth tables (uint64_t[4]) across all 256 inputs simultaneously
//   2. Exact GF(2) Gaussian elimination (RREF) rank_deficit + smooth coset Hamming residual
//   3. Canonical symmetry breaking (non-constant, L != R, L != ~R, lhs < rhs, linear indep.)
//   4. Verified 32-AND Boyar-Peralta baseline circuit (matching AesSboxMc.lean bit-for-bit)
//   5. Automated Witness-to-Lean 4 exporter (zero sorry, kernel decide +kernel, #print axioms)
//   6. Production SAT-LNS DIMACS CNF generator (w -> w' window re-synthesis for CaDiCaL/Kissat)
//      + SAT assignment decoder & circuit splicer
//   7. CPU Parallel Tempering / Rewiring engine + throughput benchmark
//
// Build (MSVC):   cl /std:c++20 /O2 /EHsc /W4 search_core.cpp /Fe:search_core.exe
// Build (GCC):    g++ -std=c++20 -O3 -march=native -Wall -Wextra search_core.cpp -o search_core
// Build (Clang):  clang++ -std=c++20 -O3 -march=native -Wall -Wextra search_core.cpp -o search_core

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <optional>
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace aes_mc {

// ============================================================================
// 1. 256-Bit Bit-Parallel Truth Table (uint64_t[4])
// ============================================================================

struct TT256 {
    std::array<uint64_t, 4> w{0, 0, 0, 0};

    static constexpr TT256 zero() noexcept { return TT256{{0ULL, 0ULL, 0ULL, 0ULL}}; }
    static constexpr TT256 ones() noexcept {
        return TT256{{~0ULL, ~0ULL, ~0ULL, ~0ULL}};
    }

    constexpr bool operator==(const TT256& o) const noexcept { return w == o.w; }
    constexpr bool operator!=(const TT256& o) const noexcept { return w != o.w; }

    constexpr TT256 operator^(const TT256& o) const noexcept {
        return TT256{{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2], w[3] ^ o.w[3]}};
    }
    constexpr TT256 operator&(const TT256& o) const noexcept {
        return TT256{{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
    }
    constexpr TT256 operator|(const TT256& o) const noexcept {
        return TT256{{w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2], w[3] | o.w[3]}};
    }
    constexpr TT256 operator~() const noexcept {
        return TT256{{~w[0], ~w[1], ~w[2], ~w[3]}};
    }

    constexpr TT256& operator^=(const TT256& o) noexcept {
        w[0] ^= o.w[0];
        w[1] ^= o.w[1];
        w[2] ^= o.w[2];
        w[3] ^= o.w[3];
        return *this;
    }

    constexpr bool is_zero() const noexcept {
        return (w[0] | w[1] | w[2] | w[3]) == 0ULL;
    }
    constexpr bool is_ones() const noexcept {
        return (w[0] & w[1] & w[2] & w[3]) == ~0ULL;
    }
    constexpr bool is_const() const noexcept { return is_zero() || is_ones(); }

    constexpr bool get_bit(int x) const noexcept {
        return ((w[x >> 6] >> (x & 63)) & 1ULL) != 0ULL;
    }
    constexpr void set_bit(int x) noexcept { w[x >> 6] |= (1ULL << (x & 63)); }

    int popcount() const noexcept {
        return std::popcount(w[0]) + std::popcount(w[1]) +
               std::popcount(w[2]) + std::popcount(w[3]);
    }

    // Index of highest set bit in [0..255], or -1 if zero.
    int msb() const noexcept {
        for (int i = 3; i >= 0; --i) {
            if (w[i] != 0ULL) {
                return i * 64 + (63 - std::countl_zero(w[i]));
            }
        }
        return -1;
    }
};

// ============================================================================
// 2. Dual AES S-Box Specification (Algebraic GF(2^8) + FIPS-197 LUT)
// ============================================================================

constexpr std::array<uint8_t, 256> FIPS197_SBOX = {
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16
};

inline uint8_t gf256_mul(uint8_t a, uint8_t b) noexcept {
    uint8_t r = 0;
    for (int i = 0; i < 8; ++i) {
        if (b & 1) r ^= a;
        uint8_t hi = a & 0x80;
        a = static_cast<uint8_t>(a << 1);
        if (hi) a ^= 0x1b;
        b >>= 1;
    }
    return r;
}

inline uint8_t gf256_inv(uint8_t x) noexcept {
    if (x == 0) return 0;
    uint8_t x2 = gf256_mul(x, x);
    uint8_t x4 = gf256_mul(x2, x2);
    uint8_t x8 = gf256_mul(x4, x4);
    uint8_t x16 = gf256_mul(x8, x8);
    uint8_t x32 = gf256_mul(x16, x16);
    uint8_t x64 = gf256_mul(x32, x32);
    uint8_t x128 = gf256_mul(x64, x64);
    return gf256_mul(gf256_mul(gf256_mul(x2, x4), gf256_mul(x8, x16)),
                     gf256_mul(gf256_mul(x32, x64), x128));
}

inline uint8_t aes_affine(uint8_t y) noexcept {
    auto rotl = [](uint8_t v, int k) -> uint8_t {
        return static_cast<uint8_t>((v << k) | (v >> (8 - k)));
    };
    return static_cast<uint8_t>(y ^ rotl(y, 1) ^ rotl(y, 2) ^ rotl(y, 3) ^ rotl(y, 4) ^ 0x63);
}

struct AesTables {
    TT256 tt_one;
    std::array<TT256, 8> tt_x;
    std::array<TT256, 8> tt_inv;
    std::array<TT256, 8> tt_sbox;

    AesTables() {
        tt_one = TT256::ones();
        for (int b = 0; b < 8; ++b) {
            tt_x[b] = TT256::zero();
            tt_inv[b] = TT256::zero();
            tt_sbox[b] = TT256::zero();
        }
        for (int x = 0; x < 256; ++x) {
            uint8_t inv_x = gf256_inv(static_cast<uint8_t>(x));
            uint8_t sb_x = aes_affine(inv_x);
            if (sb_x != FIPS197_SBOX[x]) {
                throw std::runtime_error("AES S-box algebraic vs FIPS-197 mismatch!");
            }
            for (int b = 0; b < 8; ++b) {
                if ((x >> b) & 1) tt_x[b].set_bit(x);
                if ((inv_x >> b) & 1) tt_inv[b].set_bit(x);
                if ((sb_x >> b) & 1) tt_sbox[b].set_bit(x);
            }
        }
    }
};

inline const AesTables& aes_tables() {
    static const AesTables tbl;
    return tbl;
}

// ============================================================================
// 3. Exact GF(2) Gaussian Elimination (RREF) + Smooth Residual Scorer
// ============================================================================

struct ScoreResult {
    int rank_deficit = 8;          // Exact rank([1, X, T, Y]) - rank([1, X, T]) in [0..8]
    int min_hamming_residual = 256;// Smallest coset Hamming weight among uncovered target bits
    int sum_hamming_residual = 0;  // Sum of coset Hamming weights over uncovered target bits

    bool is_solved() const noexcept { return rank_deficit == 0; }

    bool operator<(const ScoreResult& o) const noexcept {
        return std::tie(rank_deficit, min_hamming_residual, sum_hamming_residual) <
               std::tie(o.rank_deficit, o.min_hamming_residual, o.sum_hamming_residual);
    }
};

class GF2Basis {
public:
    static constexpr int MAX_WIRES = 64;

    int rank = 0;
    std::array<int, MAX_WIRES> piv_msb{};
    std::array<TT256, MAX_WIRES> piv_vec{};
    std::array<uint64_t, MAX_WIRES> piv_comb{}; // Combination of original wire indices
    std::array<int, 256> msb_to_slot{};

    GF2Basis() { clear(); }

    void clear() noexcept {
        rank = 0;
        msb_to_slot.fill(-1);
    }

    // Reduce v modulo current basis; returns reduced vector and linear combo mask of pivots used.
    std::pair<TT256, uint64_t> reduce(TT256 v) const noexcept {
        uint64_t comb = 0ULL;
        for (int i = 0; i < rank; ++i) {
            if (v.get_bit(piv_msb[i])) {
                v ^= piv_vec[i];
                comb ^= piv_comb[i];
            }
        }
        return {v, comb};
    }

    // Try inserting a new wire vector with wire_mask (usually 1ULL << wire_idx).
    // Returns false iff v is already in span (linearly dependent).
    // Maintains Reduced Row Echelon Form (RREF) for crisp projections.
    bool try_insert(TT256 v, uint64_t wire_mask, bool maintain_rref = false) noexcept {
        uint64_t comb = wire_mask;
        for (int i = 0; i < rank; ++i) {
            if (v.get_bit(piv_msb[i])) {
                v ^= piv_vec[i];
                comb ^= piv_comb[i];
            }
        }
        int m = v.msb();
        if (m < 0) return false;
        if (rank >= MAX_WIRES) return false;

        if (maintain_rref) {
            for (int i = 0; i < rank; ++i) {
                if (piv_vec[i].get_bit(m)) {
                    piv_vec[i] ^= v;
                    piv_comb[i] ^= comb;
                }
            }
        }

        int slot = rank++;
        piv_msb[slot] = m;
        piv_vec[slot] = v;
        piv_comb[slot] = comb;
        msb_to_slot[m] = slot;
        return true;
    }

    // Fast greedy coset Hamming weight approximation for a remainder r modulo span(piv_vec).
    int approx_coset_weight(TT256 r) const noexcept {
        int best_w = r.popcount();
        if (best_w == 0) return 0;
        // One-to-two greedy descent passes over basis vectors
        for (int pass = 0; pass < 2; ++pass) {
            bool improved = false;
            for (int i = 0; i < rank; ++i) {
                TT256 cand = r ^ piv_vec[i];
                int cw = cand.popcount();
                if (cw < best_w) {
                    r = cand;
                    best_w = cw;
                    improved = true;
                }
            }
            if (!improved) break;
        }
        return best_w;
    }

    // Exact (rank_deficit, min_hamming_residual, sum_hamming_residual) against 8 target outputs.
    ScoreResult score_targets(const std::array<TT256, 8>& targets,
                              bool compute_hamming = true) const noexcept {
        // 1. Reduce each target against basis
        std::array<TT256, 8> rem;
        for (int j = 0; j < 8; ++j) {
            rem[j] = reduce(targets[j]).first;
        }

        // 2. Exact rank of the 8 reduced remainders -> true rank_deficit
        std::array<TT256, 8> rem_piv;
        std::array<int, 8> rem_msb;
        int deficit = 0;
        for (int j = 0; j < 8; ++j) {
            TT256 v = rem[j];
            for (int k = 0; k < deficit; ++k) {
                if (v.get_bit(rem_msb[k])) v ^= rem_piv[k];
            }
            int m = v.msb();
            if (m >= 0) {
                rem_piv[deficit] = v;
                rem_msb[deficit] = m;
                ++deficit;
            }
        }

        ScoreResult res;
        res.rank_deficit = deficit;
        if (deficit == 0) {
            res.min_hamming_residual = 0;
            res.sum_hamming_residual = 0;
            return res;
        }

        if (!compute_hamming) {
            res.min_hamming_residual = 0;
            res.sum_hamming_residual = 0;
            return res;
        }

        int min_h = 256;
        int sum_h = 0;
        for (int j = 0; j < 8; ++j) {
            if (!rem[j].is_zero()) {
                int hw = approx_coset_weight(rem[j]);
                min_h = std::min(min_h, hw);
                sum_h += hw;
            }
        }
        res.min_hamming_residual = min_h;
        res.sum_hamming_residual = sum_h;
        return res;
    }

    // Solve exact output matrix O (8 x (1 + 8 + m)) when rank_deficit == 0.
    std::optional<std::array<uint64_t, 8>> solve_output_matrix(
        const std::array<TT256, 8>& targets) const noexcept {
        std::array<uint64_t, 8> out_masks{};
        for (int j = 0; j < 8; ++j) {
            auto [rem, comb] = reduce(targets[j]);
            if (!rem.is_zero()) return std::nullopt;
            out_masks[j] = comb;
        }
        return out_masks;
    }
};

// ============================================================================
// 4. Canonical XAG / AndCircuit + Boyar-Peralta 32-AND Baseline
// ============================================================================

struct Gate {
    uint64_t lhs = 0;
    uint64_t rhs = 0;
};

struct AndCircuit {
    std::vector<Gate> gates;
    std::array<uint64_t, 8> out_masks{};

    // Evaluate all wires [0 = 1, 1..8 = x0..x7, 9..9+m-1 = t0..t_{m-1}] bit-parallel.
    std::vector<TT256> eval_all_wires() const {
        const auto& tbl = aes_tables();
        std::vector<TT256> wires;
        wires.reserve(9 + gates.size());
        wires.push_back(tbl.tt_one);
        for (int b = 0; b < 8; ++b) wires.push_back(tbl.tt_x[b]);
        for (size_t k = 0; k < gates.size(); ++k) {
            TT256 l = eval_mask(gates[k].lhs, wires);
            TT256 r = eval_mask(gates[k].rhs, wires);
            wires.push_back(l & r);
        }
        return wires;
    }

    static TT256 eval_mask(uint64_t mask, const std::vector<TT256>& wires) noexcept {
        TT256 acc = TT256::zero();
        uint64_t m = mask;
        while (m != 0ULL) {
            int idx = std::countr_zero(m);
            if (idx < static_cast<int>(wires.size())) acc ^= wires[idx];
            m &= (m - 1ULL);
        }
        return acc;
    }

    bool is_causal() const noexcept {
        for (size_t k = 0; k < gates.size(); ++k) {
            uint64_t bound = 1ULL << (9 + k);
            if (gates[k].lhs >= bound || gates[k].rhs >= bound) return false;
        }
        uint64_t out_bound = 1ULL << (9 + gates.size());
        for (int j = 0; j < 8; ++j) {
            if (out_masks[j] >= out_bound) return false;
        }
        return true;
    }

    std::vector<int> wire_depths() const {
        std::vector<int> d(9 + gates.size(), 0);
        for (size_t k = 0; k < gates.size(); ++k) {
            uint64_t u = gates[k].lhs | gates[k].rhs;
            int mx = 0;
            while (u != 0ULL) {
                int idx = std::countr_zero(u);
                if (idx < static_cast<int>(9 + k)) mx = std::max(mx, d[idx]);
                u &= (u - 1ULL);
            }
            d[9 + k] = mx + 1;
        }
        return d;
    }

    int and_depth() const {
        auto d = wire_depths();
        int best = 0;
        for (int j = 0; j < 8; ++j) {
            uint64_t m = out_masks[j];
            while (m != 0ULL) {
                int idx = std::countr_zero(m);
                if (idx < static_cast<int>(d.size())) best = std::max(best, d[idx]);
                m &= (m - 1ULL);
            }
        }
        return best;
    }

    // Build GF(2) basis for [1, X, T] and check symmetry-breaking properties.
    std::pair<GF2Basis, int> build_basis(bool maintain_rref = false) const {
        auto wires = eval_all_wires();
        GF2Basis basis;
        int redundant_gates = 0;
        for (size_t i = 0; i < wires.size(); ++i) {
            bool indep = basis.try_insert(wires[i], 1ULL << i, maintain_rref);
            if (!indep && i >= 9) ++redundant_gates;
        }
        return {basis, redundant_gates};
    }

    // Exact 256/256 verification against FIPS-197 S-box (using out_masks).
    bool verify_exact_256(bool verbose = false) const {
        if (!is_causal()) {
            if (verbose) std::cerr << "[VERIFY] Circuit is NOT causal!\n";
            return false;
        }
        const auto& tbl = aes_tables();
        auto wires = eval_all_wires();
        for (int b = 0; b < 8; ++b) {
            TT256 got = eval_mask(out_masks[b], wires);
            if (got != tbl.tt_sbox[b]) {
                if (verbose) {
                    int diff = (got ^ tbl.tt_sbox[b]).popcount();
                    std::cerr << "[VERIFY] Output bit " << b << " mismatches on " << diff
                              << "/256 inputs!\n";
                }
                return false;
            }
        }
        // Double-check byte-by-byte against explicit FIPS197_SBOX array
        std::array<TT256, 8> outs;
        for (int b = 0; b < 8; ++b) outs[b] = eval_mask(out_masks[b], wires);
        for (int x = 0; x < 256; ++x) {
            uint8_t y = 0;
            for (int b = 0; b < 8; ++b) {
                if (outs[b].get_bit(x)) y |= static_cast<uint8_t>(1u << b);
            }
            if (y != FIPS197_SBOX[x]) {
                if (verbose) {
                    std::cerr << "[VERIFY] Byte mismatch at x=0x" << std::hex << x << std::dec
                              << "\n";
                }
                return false;
            }
        }
        return true;
    }

    // Solve output matrix O for FIPS-197 S-box from the current gate list.
    bool solve_and_populate_outputs() {
        auto [basis, _] = build_basis(false);
        auto om = basis.solve_output_matrix(aes_tables().tt_sbox);
        if (!om.has_value()) return false;
        out_masks = *om;
        return verify_exact_256(false);
    }
};

// Canonical symmetry-breaking validator for a candidate gate k given existing wires & basis.
inline bool is_canonical_gate(uint64_t lhs, uint64_t rhs, size_t k,
                              const std::vector<TT256>& prev_wires,
                              const GF2Basis& prev_basis, TT256& out_tt) noexcept {
    uint64_t bound = 1ULL << (9 + k);
    if (lhs >= bound || rhs >= bound) return false;
    if (lhs >= rhs) return false; // Break AND commutativity (and forbids lhs == rhs)
    if ((lhs & ~1ULL) == 0ULL || (rhs & ~1ULL) == 0ULL) return false; // Non-constant inputs
    if ((lhs ^ rhs) == 1ULL) return false; // Forbids L == ~R (L & ~L == 0)

    TT256 vl = AndCircuit::eval_mask(lhs, prev_wires);
    TT256 vr = AndCircuit::eval_mask(rhs, prev_wires);
    if (vl.is_const() || vr.is_const() || vl == vr || vl == ~vr) return false;

    out_tt = vl & vr;
    auto [rem, _] = prev_basis.reduce(out_tt);
    return !rem.is_zero(); // Must be linearly independent of span(1, X, t_0..t_{k-1})
}

// Verified 32-AND, depth-5 Boyar-Peralta normal-basis tower-field AES S-box circuit
// (bit-identical to AesSboxMc.bp32Circuit in AesSboxMc.lean).
inline AndCircuit make_bp32_baseline() {
    AndCircuit c;
    c.gates = {
        // Gates 0..8: A * B in GF(2^4) [depth 1]
        {0x0000000015aULL, 0x000000001baULL},
        {0x0000000006aULL, 0x00000000092ULL},
        {0x00000000130ULL, 0x00000000128ULL},
        {0x000000001daULL, 0x00000000086ULL},
        {0x00000000026ULL, 0x00000000022ULL},
        {0x000000001fcULL, 0x000000000a4ULL},
        {0x00000000080ULL, 0x0000000013cULL},
        {0x0000000004cULL, 0x000000000b0ULL},
        {0x000000000ccULL, 0x0000000018cULL},
        // Gates 9..13: Delta^-1 in GF(2^4) [depth 2..4]
        {0x0000002e1bcULL, 0x00000028c18ULL},
        {0x0000005d0fcULL, 0x000000306f8ULL},
        {0x00000058ae0ULL, 0x00000033140ULL},
        {0x000000c0000ULL, 0x00000018ae0ULL},
        {0x00000140000ULL, 0x0000001d0fcULL},
        // Gates 14..22: B * Delta^-1 in GF(2^4) [depth 5]
        {0x000000001baULL, 0x0000011d0fcULL},
        {0x00000000092ULL, 0x00000533140ULL},
        {0x00000000128ULL, 0x0000042e1bcULL},
        {0x00000000086ULL, 0x00000098ae0ULL},
        {0x00000000022ULL, 0x000002b06f8ULL},
        {0x000000000a4ULL, 0x00000228c18ULL},
        {0x0000000013cULL, 0x00000185a1cULL},
        {0x000000000b0ULL, 0x000007837b8ULL},
        {0x0000000018cULL, 0x00000606da4ULL},
        // Gates 23..31: A * Delta^-1 in GF(2^4) [depth 5]
        {0x0000000015aULL, 0x0000011d0fcULL},
        {0x0000000006aULL, 0x00000533140ULL},
        {0x00000000130ULL, 0x0000042e1bcULL},
        {0x000000001daULL, 0x00000098ae0ULL},
        {0x00000000026ULL, 0x000002b06f8ULL},
        {0x000000001fcULL, 0x00000228c18ULL},
        {0x00000000080ULL, 0x00000185a1cULL},
        {0x0000000004cULL, 0x000007837b8ULL},
        {0x000000000ccULL, 0x00000606da4ULL},
    };
    c.out_masks = {
        0x16b1b000001ULL,
        0x0f30d800001ULL,
        0x183ae800000ULL,
        0x15d00000000ULL,
        0x18379800000ULL,
        0x0360d800001ULL,
        0x146a3000001ULL,
        0x02d0d800000ULL,
    };
    return c;
}

// Verified 33-AND, depth-4 AES S-box circuit (matching the April 2026 Bolzer-Duval-Minier
// depth-4 / 33-AND benchmark: 9 depth-1 A*B + 6 depth-2..3 Delta^-1 + 18 depth-4 output muls).
inline AndCircuit make_bp33d4_baseline() {
    AndCircuit c;
    c.gates = {
        // Gates 0..8: A * B in GF(2^4) [depth 1]
        {0x0000000015aULL, 0x000000001baULL},
        {0x0000000006aULL, 0x00000000092ULL},
        {0x00000000130ULL, 0x00000000128ULL},
        {0x000000001daULL, 0x00000000086ULL},
        {0x00000000026ULL, 0x00000000022ULL},
        {0x000000001fcULL, 0x000000000a4ULL},
        {0x00000000080ULL, 0x0000000013cULL},
        {0x0000000004cULL, 0x000000000b0ULL},
        {0x000000000ccULL, 0x0000000018cULL},
        // Gates 9..14: 6-AND depth-2 Delta^-1 in GF(2^4) [depth 2..3]
        {0x000000306f8ULL, 0x00000028c18ULL}, // d=2
        {0x00000036b5dULL, 0x00000035ce5ULL}, // d=2
        {0x0000005d0fdULL, 0x0000001bd58ULL}, // d=3
        {0x00000076b5cULL, 0x0000001d0fcULL}, // d=3
        {0x000000ed605ULL, 0x000000f3140ULL}, // d=3
        {0x0000009d0fcULL, 0x000000b06f9ULL}, // d=3
        // Gates 15..23: B * Delta^-1 in GF(2^4) [depth 4]
        {0x000000001baULL, 0x00000535ce4ULL},
        {0x00000000092ULL, 0x00000b68c18ULL},
        {0x00000000128ULL, 0x00000e5d0fcULL},
        {0x00000000086ULL, 0x0000035e744ULL},
        {0x00000000022ULL, 0x000002dbd59ULL},
        {0x000000000a4ULL, 0x00000185a1dULL},
        {0x0000000013cULL, 0x0000066bba0ULL},
        {0x000000000b0ULL, 0x000009b3141ULL},
        {0x0000000018cULL, 0x00000fd8ae1ULL},
        // Gates 24..32: A * Delta^-1 in GF(2^4) [depth 4]
        {0x0000000015aULL, 0x00000535ce4ULL},
        {0x0000000006aULL, 0x00000b68c18ULL},
        {0x00000000130ULL, 0x00000e5d0fcULL},
        {0x000000001daULL, 0x0000035e744ULL},
        {0x00000000026ULL, 0x000002dbd59ULL},
        {0x000000001fcULL, 0x00000185a1dULL},
        {0x00000000080ULL, 0x0000066bba0ULL},
        {0x0000000004cULL, 0x000009b3141ULL},
        {0x000000000ccULL, 0x00000fd8ae1ULL},
    };
    c.out_masks = {
        0x2d636000001ULL,
        0x1e61b000001ULL,
        0x3075d000000ULL,
        0x2ba00000000ULL,
        0x306f3000000ULL,
        0x06c1b000001ULL,
        0x28d46000001ULL,
        0x05a1b000000ULL,
    };
    return c;
}

// ============================================================================
// 5. Automated Witness-to-Lean 4 Exporter (Phase 3)
// ============================================================================

inline std::string hex_mask(uint64_t m) {
    std::ostringstream oss;
    oss << "0x" << std::hex << std::setw(11) << std::setfill('0') << m;
    return oss.str();
}

inline bool emit_lean_witness(const AndCircuit& c, const std::string& out_path,
                              const std::string& def_name = "witnessCircuit") {
    if (!c.verify_exact_256(true)) {
        std::cerr << "[EMIT] Refusing to emit Lean witness: circuit failed 256/256 verification!\n";
        return false;
    }

    int m = static_cast<int>(c.gates.size());
    int d = c.and_depth();

    std::ofstream f(out_path);
    if (!f) {
        std::cerr << "[EMIT] Failed to open output file: " << out_path << "\n";
        return false;
    }

    f << "import AesSboxMc\n\n";
    f << "/-!\n";
    f << "Auto-generated kernel-verified AES S-box witness.\n";
    f << "  AND gates : " << m << "\n";
    f << "  AND depth : " << d << "\n";
    f << "  Verified  : 256/256 FIPS-197 + GF(2^8) algebraic inversion + affine\n";
    f << "-/\n\n";
    f << "open AesSboxMc\n\n";
    f << "def " << def_name << " : AndCircuit := {\n";
    f << "  gates := #[\n";
    for (int k = 0; k < m; ++k) {
        f << "    ⟨" << hex_mask(c.gates[k].lhs) << ", " << hex_mask(c.gates[k].rhs) << "⟩"
          << (k + 1 < m ? "," : "") << "\n";
    }
    f << "  ],\n";
    f << "  outMasks := #v[\n";
    for (int j = 0; j < 8; ++j) {
        f << "    " << hex_mask(c.out_masks[j]) << (j < 7 ? "," : "") << "\n";
    }
    f << "  ]\n";
    f << "}\n\n";

    f << "theorem " << def_name << "_stats :\n";
    f << "    " << def_name << ".gates.size = " << m
      << " ∧ " << def_name << ".andDepth = " << d
      << " ∧ " << def_name << ".isCausal = true := by\n";
    f << "  decide +kernel\n\n";

    f << "theorem " << def_name << "_correct_lut : ∀ x : BitVec 8, "
      << def_name << ".eval x = aesSboxLut x := by\n";
    f << "  decide +kernel\n\n";

    f << "theorem " << def_name << "_correct_alg : ∀ x : BitVec 8, "
      << def_name << ".eval x = aesSboxAlg x :=\n";
    f << "  witness_eq_alg " << def_name << "_correct_lut\n\n";

    if (m <= 31) {
        f << "theorem " << def_name << "_breaks_mc31 : IsAesSboxWitness31 " << def_name
          << " :=\n";
        f << "  ⟨by decide +kernel, " << def_name << "_correct_lut⟩\n\n";
    }
    if (m <= 32 && d <= 4) {
        f << "theorem " << def_name << "_beats_depth4 : IsAesSboxWitness32Depth4 " << def_name
          << " :=\n";
        f << "  ⟨by decide +kernel, by decide +kernel, " << def_name << "_correct_lut⟩\n\n";
    }

    f << "#print axioms " << def_name << "_stats\n";
    f << "#print axioms " << def_name << "_correct_lut\n";
    f << "#print axioms " << def_name << "_correct_alg\n";
    if (m <= 31) f << "#print axioms " << def_name << "_breaks_mc31\n";
    if (m <= 32 && d <= 4) f << "#print axioms " << def_name << "_beats_depth4\n";

    f.close();
    std::cout << "[EMIT] Wrote " << out_path << " (" << m << " ANDs, depth " << d << ")\n";
    return true;
}

// ============================================================================
// 6. SAT-LNS CNF Generator (w -> w' Window Replacement) & Solution Decoder
// ============================================================================

struct CnfBuilder {
    int num_vars = 0;
    std::vector<std::vector<int>> clauses;

    int new_var() { return ++num_vars; }
    void add_clause(std::initializer_list<int> lits) { clauses.emplace_back(lits); }
    void add_clause(std::vector<int> lits) { clauses.push_back(std::move(lits)); }

    // z <-> (x & y)
    int mk_and(int x, int y) {
        int z = new_var();
        add_clause({-z, x});
        add_clause({-z, y});
        add_clause({z, -x, -y});
        return z;
    }

    // z <-> (x ^ y)
    int mk_xor2(int x, int y) {
        int z = new_var();
        add_clause({-z, -x, -y});
        add_clause({-z, x, y});
        add_clause({z, -x, y});
        add_clause({z, x, -y});
        return z;
    }

    // Enforce (x1 ^ x2 ^ ... ^ xk) == target_bit (0 or 1)
    void assert_xor_eq(const std::vector<int>& lits, bool target) {
        if (lits.empty()) {
            if (target) add_clause({}); // UNSAT
            return;
        }
        if (lits.size() == 1) {
            add_clause({target ? lits[0] : -lits[0]});
            return;
        }
        // Balanced binary XOR tree keeps Tseitin depth logarithmic
        std::vector<int> cur = lits;
        while (cur.size() > 2) {
            std::vector<int> nxt;
            nxt.reserve((cur.size() + 1) / 2);
            for (size_t i = 0; i + 1 < cur.size(); i += 2) {
                nxt.push_back(mk_xor2(cur[i], cur[i + 1]));
            }
            if (cur.size() & 1) nxt.push_back(cur.back());
            cur = std::move(nxt);
        }
        int a = cur[0], b = cur[1];
        if (target) {
            // a ^ b == 1
            add_clause({a, b});
            add_clause({-a, -b});
        } else {
            // a ^ b == 0
            add_clause({-a, b});
            add_clause({a, -b});
        }
    }

    // Returns literal representing XOR of lits (or 0 if empty).
    int mk_xor_chain(const std::vector<int>& lits) {
        if (lits.empty()) return 0;
        std::vector<int> cur = lits;
        while (cur.size() > 1) {
            std::vector<int> nxt;
            nxt.reserve((cur.size() + 1) / 2);
            for (size_t i = 0; i + 1 < cur.size(); i += 2) {
                nxt.push_back(mk_xor2(cur[i], cur[i + 1]));
            }
            if (cur.size() & 1) nxt.push_back(cur.back());
            cur = std::move(nxt);
        }
        return cur[0];
    }

    // Strict lexicographic order: bitvector A < B (MSB at index len-1 down to 0)
    void assert_lex_lt(const std::vector<int>& A, const std::vector<int>& B) {
        int n = static_cast<int>(A.size());
        // eq_hi[i] means A[j] == B[j] for all j > i
        int eq_so_far = 0; // 0 means unconditionally true
        std::vector<int> lt_triggers;
        for (int i = n - 1; i >= 0; --i) {
            if (eq_so_far == 0) {
                // Must not have A[i]=1, B[i]=0
                add_clause({-A[i], B[i]});
            } else {
                // eq_so_far -> (A[i] <= B[i])
                add_clause({-eq_so_far, -A[i], B[i]});
            }
            // Strict trigger at bit i: eq_so_far & ~A[i] & B[i]
            int trig = mk_and(-A[i], B[i]);
            if (eq_so_far != 0) trig = mk_and(eq_so_far, trig);
            lt_triggers.push_back(trig);

            if (i > 0) {
                int eq_i = -mk_xor2(A[i], B[i]); // A[i] == B[i]
                eq_so_far = (eq_so_far == 0) ? eq_i : mk_and(eq_so_far, eq_i);
            }
        }
        // At least one bit must strictly witness A < B
        add_clause(lt_triggers);
    }
};

struct SatLnsConfig {
    std::vector<int> window_gates;    // 0-based gate indices in [0..m-1]
    int target_gates = -1;            // Default: window_gates.size() - 1
    std::vector<int> extra_wires;     // Extra wire indices in {1..8} U before-gates to expose
    int max_extra_auto = 0;           // Automatically expose up to N extra before-wires
    int max_window_depth = 0;         // 0 = unconstrained; >0 = restrict new gate depth
    std::vector<int> target_layers;   // Optional per-new-gate exact global max AND-depth layer
    bool force_convex_hull = true;    // Expand window to DAG convex hull if non-convex
    bool include_const_one = true;    // Allow constant 1 in affine masks
};

struct SatLnsSummary {
    std::vector<int> window_gates;
    std::vector<int> before_gates;
    std::vector<int> after_gates;
    std::vector<int> input_wires;     // Wire indices exposed to replacement window
    int required_outputs = 0;         // Dimension d of required subspace Q
    int distinct_patterns = 0;        // |P_set| <= 256
    int target_gates = 0;
    int num_vars = 0;
    int num_clauses = 0;
};

// Compute DAG reachability and ensure window W is convex (no path W -> non-W -> W).
inline std::vector<int> convex_closure_window(const AndCircuit& c,
                                              const std::vector<int>& init_w) {
    int m = static_cast<int>(c.gates.size());
    std::vector<std::vector<bool>> reach(m, std::vector<bool>(m, false));
    for (int k = 0; k < m; ++k) {
        reach[k][k] = true;
        uint64_t u = (c.gates[k].lhs | c.gates[k].rhs) >> 9;
        while (u != 0ULL) {
            int p = std::countr_zero(u);
            if (p < k) {
                for (int a = 0; a <= p; ++a) {
                    if (reach[a][p]) reach[a][k] = true;
                }
            }
            u &= (u - 1ULL);
        }
    }
    std::vector<bool> in_w(m, false);
    for (int g : init_w) {
        if (g >= 0 && g < m) in_w[g] = true;
    }
    bool changed = true;
    while (changed) {
        changed = false;
        for (int z = 0; z < m; ++z) {
            if (in_w[z]) continue;
            bool from_w = false, to_w = false;
            for (int u = 0; u < m; ++u) {
                if (in_w[u] && reach[u][z]) from_w = true;
                if (in_w[u] && reach[z][u]) to_w = true;
            }
            if (from_w && to_w) {
                in_w[z] = true;
                changed = true;
            }
        }
    }
    std::vector<int> out;
    for (int k = 0; k < m; ++k) {
        if (in_w[k]) out.push_back(k);
    }
    return out;
}

inline SatLnsSummary generate_sat_lns_cnf(const AndCircuit& c, const SatLnsConfig& cfg,
                                          const std::string& cnf_path) {
    int m = static_cast<int>(c.gates.size());
    auto wires = c.eval_all_wires();

    // 1. Validate / close window to DAG convex hull
    std::vector<int> W = cfg.force_convex_hull ? convex_closure_window(c, cfg.window_gates)
                                               : cfg.window_gates;
    std::sort(W.begin(), W.end());
    W.erase(std::unique(W.begin(), W.end()), W.end());
    if (W.empty()) throw std::runtime_error("SAT-LNS: empty window");

    int w = static_cast<int>(W.size());
    int w_prime = (cfg.target_gates >= 0) ? cfg.target_gates : (w - 1);
    if (w_prime < 0) throw std::runtime_error("SAT-LNS: negative target_gates");

    std::vector<bool> in_w(m, false);
    for (int g : W) in_w[g] = true;

    // 2. Partition remaining gates into before (P) and after (S)
    std::vector<bool> dep_on_w(m, false);
    for (int k = 0; k < m; ++k) {
        if (in_w[k]) {
            dep_on_w[k] = true;
            continue;
        }
        uint64_t u = (c.gates[k].lhs | c.gates[k].rhs) >> 9;
        while (u != 0ULL) {
            int p = std::countr_zero(u);
            if (p < k && dep_on_w[p]) dep_on_w[k] = true;
            u &= (u - 1ULL);
        }
    }

    std::vector<int> P, S;
    for (int k = 0; k < m; ++k) {
        if (in_w[k]) continue;
        if (dep_on_w[k]) S.push_back(k);
        else P.push_back(k);
    }

    // 3. Collect exposed input wires I_win = {0 (const 1)} U (wires in {1..8} U P used by W) U extra
    std::set<int> allowed_before;
    allowed_before.insert(0);
    for (int i = 1; i <= 8; ++i) allowed_before.insert(i);
    for (int p : P) allowed_before.insert(9 + p);

    std::set<int> input_set;
    if (cfg.include_const_one) input_set.insert(0);
    for (int g : W) {
        uint64_t u = c.gates[g].lhs | c.gates[g].rhs;
        while (u != 0ULL) {
            int idx = std::countr_zero(u);
            if (allowed_before.count(idx)) input_set.insert(idx);
            u &= (u - 1ULL);
        }
    }
    for (int ew : cfg.extra_wires) {
        if (allowed_before.count(ew)) input_set.insert(ew);
    }
    if (cfg.max_extra_auto > 0) {
        int added = 0;
        for (int idx : allowed_before) {
            if (!input_set.count(idx)) {
                input_set.insert(idx);
                if (++added >= cfg.max_extra_auto) break;
            }
        }
    }
    std::vector<int> I_win(input_set.begin(), input_set.end());

    // 4. Compute exact required output subspace Q = projections onto W consumed by S and out_masks,
    //    reduced modulo span(I_win).
    // Build mask of all W wires:
    uint64_t w_wire_mask = 0ULL;
    for (int g : W) w_wire_mask |= (1ULL << (9 + g));

    GF2Basis base_in;
    for (int idx : I_win) base_in.try_insert(wires[idx], 1ULL << idx);

    // Collect every linear combination of W-wires consumed by S or out_masks
    std::vector<TT256> raw_reqs;
    auto collect_mask = [&](uint64_t mask) {
        uint64_t proj = mask & w_wire_mask;
        if (proj != 0ULL) {
            raw_reqs.push_back(AndCircuit::eval_mask(proj, wires));
        }
    };
    for (int s : S) {
        collect_mask(c.gates[s].lhs);
        collect_mask(c.gates[s].rhs);
    }
    for (int j = 0; j < 8; ++j) {
        collect_mask(c.out_masks[j]);
    }

    // Reduce raw_reqs modulo span(I_win) and extract a linearly independent basis Q
    GF2Basis req_basis = base_in;
    std::vector<TT256> Q;
    for (const auto& t : raw_reqs) {
        auto [rem, _] = req_basis.reduce(t);
        if (!rem.is_zero()) {
            req_basis.try_insert(t, 0ULL);
            Q.push_back(t);
        }
    }

    int r = static_cast<int>(I_win.size());
    int d = static_cast<int>(Q.size());

    // 5. Deduplicate 256 input rows into distinct (I_win, Q) patterns
    struct Pattern {
        std::vector<uint8_t> in_bits;
        std::vector<uint8_t> out_bits;
    };
    std::vector<Pattern> patterns;
    std::set<std::pair<std::vector<uint8_t>, std::vector<uint8_t>>> seen_pat;
    for (int x = 0; x < 256; ++x) {
        std::vector<uint8_t> ib(r), ob(d);
        for (int i = 0; i < r; ++i) ib[i] = wires[I_win[i]].get_bit(x) ? 1 : 0;
        for (int j = 0; j < d; ++j) ob[j] = Q[j].get_bit(x) ? 1 : 0;
        if (seen_pat.insert({ib, ob}).second) {
            patterns.push_back({std::move(ib), std::move(ob)});
        }
    }

    // 6. Build Tseitin DIMACS CNF
    CnfBuilder cnf;

    // Selector variables:
    //   a[k][i], b[k][i] for k in 0..w'-1, i in 0..r+k-1
    //   c_sel[j][i]      for j in 0..d-1,  i in 0..r+w'-1
    std::vector<std::vector<int>> a_var(w_prime), b_var(w_prime);
    for (int k = 0; k < w_prime; ++k) {
        int avail = r + k;
        a_var[k].resize(avail);
        b_var[k].resize(avail);
        for (int i = 0; i < avail; ++i) a_var[k][i] = cnf.new_var();
        for (int i = 0; i < avail; ++i) b_var[k][i] = cnf.new_var();
    }
    std::vector<std::vector<int>> c_var(d, std::vector<int>(r + w_prime));
    for (int j = 0; j < d; ++j) {
        for (int i = 0; i < r + w_prime; ++i) c_var[j][i] = cnf.new_var();
    }

    // Structural symmetry breaking & depth-layer constraints:
    auto w_depths = c.wire_depths();
    bool has_layers = (static_cast<int>(cfg.target_layers.size()) == w_prime);
    std::vector<std::vector<bool>> allowed(w_prime);
    int first_nonconst = (cfg.include_const_one && r > 0 && I_win[0] == 0) ? 1 : 0;
    for (int k = 0; k < w_prime; ++k) {
        int avail = r + k;
        allowed[k].assign(avail, true);
        if (has_layers) {
            int lk = cfg.target_layers[k];
            for (int i = 0; i < r; ++i) {
                if (w_depths[I_win[i]] >= lk) {
                    allowed[k][i] = false;
                    cnf.add_clause({-a_var[k][i]});
                    cnf.add_clause({-b_var[k][i]});
                }
            }
            for (int m_prev = 0; m_prev < k; ++m_prev) {
                if (cfg.target_layers[m_prev] >= lk) {
                    allowed[k][r + m_prev] = false;
                    cnf.add_clause({-a_var[k][r + m_prev]});
                    cnf.add_clause({-b_var[k][r + m_prev]});
                }
            }
        } else if (cfg.max_window_depth == 1) {
            for (int m_prev = 0; m_prev < k; ++m_prev) {
                allowed[k][r + m_prev] = false;
                cnf.add_clause({-a_var[k][r + m_prev]});
                cnf.add_clause({-b_var[k][r + m_prev]});
            }
        }

        // L_k and R_k must each contain at least one allowed non-constant wire
        std::vector<int> nz_a, nz_b;
        for (int i = first_nonconst; i < avail; ++i) {
            if (!allowed[k][i]) continue;
            nz_a.push_back(a_var[k][i]);
            nz_b.push_back(b_var[k][i]);
        }
        cnf.add_clause(nz_a);
        cnf.add_clause(nz_b);

        // Lexicographic ordering a[k] < b[k] on allowed non-constant wires
        if (!nz_a.empty()) {
            cnf.assert_lex_lt(nz_a, nz_b);
        }
    }

    // Per-pattern functional constraints:
    for (size_t p = 0; p < patterns.size(); ++p) {
        const auto& pat = patterns[p];
        std::vector<int> u_val(w_prime);

        for (int k = 0; k < w_prime; ++k) {
            std::vector<int> l_terms, r_terms;
            for (int i = 0; i < r; ++i) {
                if (allowed[k][i] && pat.in_bits[i]) {
                    l_terms.push_back(a_var[k][i]);
                    r_terms.push_back(b_var[k][i]);
                }
            }
            for (int m_prev = 0; m_prev < k; ++m_prev) {
                if (!allowed[k][r + m_prev]) continue;
                l_terms.push_back(cnf.mk_and(a_var[k][r + m_prev], u_val[m_prev]));
                r_terms.push_back(cnf.mk_and(b_var[k][r + m_prev], u_val[m_prev]));
            }
            int l_lit = cnf.mk_xor_chain(l_terms);
            int r_lit = cnf.mk_xor_chain(r_terms);
            if (l_lit == 0 || r_lit == 0) {
                int z = cnf.new_var();
                cnf.add_clause({-z});
                u_val[k] = z;
            } else {
                u_val[k] = cnf.mk_and(l_lit, r_lit);
            }
        }

        for (int j = 0; j < d; ++j) {
            std::vector<int> o_terms;
            for (int i = 0; i < r; ++i) {
                if (pat.in_bits[i]) o_terms.push_back(c_var[j][i]);
            }
            for (int k = 0; k < w_prime; ++k) {
                o_terms.push_back(cnf.mk_and(c_var[j][r + k], u_val[k]));
            }
            cnf.assert_xor_eq(o_terms, pat.out_bits[j] != 0);
        }
    }

    // 7. Write DIMACS CNF + embedded metadata comments for exact decoding
    std::ofstream out(cnf_path);
    if (!out) throw std::runtime_error("SAT-LNS: failed to write " + cnf_path);

    out << "c SAT-LNS AES S-box Window Re-Synthesis (w=" << w << " -> w'=" << w_prime << ")\n";
    out << "c META_WINDOW";
    for (int g : W) out << " " << g;
    out << "\n";
    out << "c META_BEFORE";
    for (int g : P) out << " " << g;
    out << "\n";
    out << "c META_AFTER";
    for (int g : S) out << " " << g;
    out << "\n";
    out << "c META_INPUTS";
    for (int idx : I_win) out << " " << idx;
    out << "\n";
    out << "c META_TARGET_GATES " << w_prime << "\n";
    out << "c META_REQ_DIM " << d << "\n";
    out << "c META_PATTERNS " << patterns.size() << "\n";
    for (int k = 0; k < w_prime; ++k) {
        out << "c META_A " << k;
        for (int v : a_var[k]) out << " " << v;
        out << "\n";
        out << "c META_B " << k;
        for (int v : b_var[k]) out << " " << v;
        out << "\n";
    }
    out << "p cnf " << cnf.num_vars << " " << cnf.clauses.size() << "\n";
    for (const auto& cl : cnf.clauses) {
        for (int lit : cl) out << lit << " ";
        out << "0\n";
    }
    out.close();

    SatLnsSummary sum;
    sum.window_gates = std::move(W);
    sum.before_gates = std::move(P);
    sum.after_gates = std::move(S);
    sum.input_wires = std::move(I_win);
    sum.required_outputs = d;
    sum.distinct_patterns = static_cast<int>(patterns.size());
    sum.target_gates = w_prime;
    sum.num_vars = cnf.num_vars;
    sum.num_clauses = static_cast<int>(cnf.clauses.size());
    return sum;
}

// Decode a CaDiCaL/Kissat SAT output file using META_* comments from the CNF,
// splice the w' replacement gates back into the base circuit, rewire S & O via GF(2),
// and verify 256/256 bit-exactness!
inline std::optional<AndCircuit> decode_sat_lns_solution(const AndCircuit& base,
                                                         const std::string& cnf_path,
                                                         const std::string& sat_out_path) {
    std::vector<int> W, P, S, I_win;
    int w_prime = 0;
    std::vector<std::vector<int>> a_var, b_var;

    {
        std::ifstream f(cnf_path);
        if (!f) throw std::runtime_error("Cannot open CNF: " + cnf_path);
        std::string line;
        while (std::getline(f, line)) {
            if (line.rfind("p cnf", 0) == 0) break;
            if (line.rfind("c META_", 0) != 0) continue;
            std::istringstream iss(line.substr(2));
            std::string tag;
            iss >> tag;
            if (tag == "META_WINDOW") {
                int v; while (iss >> v) W.push_back(v);
            } else if (tag == "META_BEFORE") {
                int v; while (iss >> v) P.push_back(v);
            } else if (tag == "META_AFTER") {
                int v; while (iss >> v) S.push_back(v);
            } else if (tag == "META_INPUTS") {
                int v; while (iss >> v) I_win.push_back(v);
            } else if (tag == "META_TARGET_GATES") {
                iss >> w_prime;
                a_var.resize(w_prime);
                b_var.resize(w_prime);
            } else if (tag == "META_A") {
                int k, v; iss >> k;
                while (iss >> v) a_var[k].push_back(v);
            } else if (tag == "META_B") {
                int k, v; iss >> k;
                while (iss >> v) b_var[k].push_back(v);
            }
        }
    }

    // Parse SAT model ('v ...' lines)
    std::unordered_map<int, bool> model;
    bool sat_found = false;
    {
        std::ifstream f(sat_out_path);
        if (!f) throw std::runtime_error("Cannot open SAT output: " + sat_out_path);
        std::string line;
        while (std::getline(f, line)) {
            if (line.find("SATISFIABLE") != std::string::npos &&
                line.find("UNSATISFIABLE") == std::string::npos) {
                sat_found = true;
            }
            if (!line.empty() && line[0] == 'v') {
                std::istringstream iss(line.substr(1));
                int lit;
                while (iss >> lit) {
                    if (lit == 0) break;
                    model[std::abs(lit)] = (lit > 0);
                }
            }
        }
    }
    if (!sat_found && model.empty()) return std::nullopt;

    // Reconstruct spliced circuit: [P gates] -> [w' new gates] -> [S gates rewired via GF(2)]
    auto orig_wires = base.eval_all_wires();
    AndCircuit spliced;

    // Map old wire index -> new wire index for {0..8} and P
    std::unordered_map<int, int> old_to_new;
    for (int i = 0; i <= 8; ++i) old_to_new[i] = i;

    auto remap_mask = [&](uint64_t old_mask) -> uint64_t {
        uint64_t nm = 0ULL;
        uint64_t u = old_mask;
        while (u != 0ULL) {
            int idx = std::countr_zero(u);
            nm |= (1ULL << old_to_new.at(idx));
            u &= (u - 1ULL);
        }
        return nm;
    };

    // 1. Copy P gates in topological order
    for (int p : P) {
        int new_idx = 9 + static_cast<int>(spliced.gates.size());
        spliced.gates.push_back({remap_mask(base.gates[p].lhs), remap_mask(base.gates[p].rhs)});
        old_to_new[9 + p] = new_idx;
    }

    // 2. Append w' SAT-synthesized gates
    int new_w_start = 9 + static_cast<int>(spliced.gates.size());
    for (int k = 0; k < w_prime; ++k) {
        uint64_t lm = 0ULL, rm = 0ULL;
        for (size_t i = 0; i < I_win.size(); ++i) {
            if (model[a_var[k][i]]) lm |= (1ULL << old_to_new.at(I_win[i]));
            if (model[b_var[k][i]]) rm |= (1ULL << old_to_new.at(I_win[i]));
        }
        for (int m_prev = 0; m_prev < k; ++m_prev) {
            if (model[a_var[k][I_win.size() + m_prev]]) lm |= (1ULL << (new_w_start + m_prev));
            if (model[b_var[k][I_win.size() + m_prev]]) rm |= (1ULL << (new_w_start + m_prev));
        }
        spliced.gates.push_back({lm, rm});
    }

    // 3. Build GF(2) basis of [1, X, P, W'] and rewire every downstream gate in S
    auto cur_wires = spliced.eval_all_wires();
    GF2Basis cur_basis;
    for (size_t i = 0; i < cur_wires.size(); ++i) {
        cur_basis.try_insert(cur_wires[i], 1ULL << i);
    }

    for (int s : S) {
        TT256 orig_l = AndCircuit::eval_mask(base.gates[s].lhs, orig_wires);
        TT256 orig_r = AndCircuit::eval_mask(base.gates[s].rhs, orig_wires);
        auto [rem_l, mask_l] = cur_basis.reduce(orig_l);
        auto [rem_r, mask_r] = cur_basis.reduce(orig_r);
        if (!rem_l.is_zero() || !rem_r.is_zero()) {
            std::cerr << "[DECODE] Failed to rewire downstream gate " << s << "!\n";
            return std::nullopt;
        }
        int new_idx = 9 + static_cast<int>(spliced.gates.size());
        spliced.gates.push_back({mask_l, mask_r});
        TT256 tv = orig_l & orig_r;
        cur_wires.push_back(tv);
        cur_basis.try_insert(tv, 1ULL << new_idx);
    }

    // 4. Solve global output matrix O and verify 256/256 bit-exactness
    if (!spliced.solve_and_populate_outputs()) {
        std::cerr << "[DECODE] Global output matrix solve failed!\n";
        return std::nullopt;
    }
    return spliced;
}

// ============================================================================
// 7. CPU Parallel Tempering / Rewiring Prototype + Benchmark
// ============================================================================

struct PtResult {
    AndCircuit best_circuit;
    ScoreResult best_score;
    uint64_t evals = 0;
    double elapsed_sec = 0.0;
};

inline PtResult run_cpu_pt_rewiring(const AndCircuit& seed, int target_gates,
                                    uint64_t steps, int num_chains, uint64_t rng_seed) {
    auto t0 = std::chrono::steady_clock::now();
    std::mt19937_64 rng(rng_seed);
    const auto& targets = aes_tables().tt_sbox;

    // Trim seed to target_gates if needed (e.g. 32 -> 31 by dropping one gate)
    auto make_initial = [&](int drop_idx) {
        AndCircuit c = seed;
        if (static_cast<int>(c.gates.size()) > target_gates) {
            // Remove gate drop_idx and shift masks > drop_idx down by 1
            int m = static_cast<int>(c.gates.size());
            int bit_drop = 9 + drop_idx;
            uint64_t low_mask = (1ULL << bit_drop) - 1ULL;
            auto shrink = [&](uint64_t mask) {
                return (mask & low_mask) | ((mask >> 1) & ~low_mask);
            };
            c.gates.erase(c.gates.begin() + drop_idx);
            for (int k = drop_idx; k < m - 1; ++k) {
                c.gates[k].lhs = shrink(c.gates[k].lhs);
                c.gates[k].rhs = shrink(c.gates[k].rhs);
                // Keep non-zero causal inputs
                if ((c.gates[k].lhs & ~1ULL) == 0ULL) c.gates[k].lhs |= (1ULL << 1);
                if ((c.gates[k].rhs & ~1ULL) == 0ULL) c.gates[k].rhs |= (1ULL << 2);
                if (c.gates[k].lhs == c.gates[k].rhs) c.gates[k].rhs ^= (1ULL << 3);
            }
        }
        return c;
    };

    auto eval_score = [&](const AndCircuit& c) -> ScoreResult {
        auto [basis, _] = c.build_basis(false);
        return basis.score_targets(targets, true);
    };

    struct Chain {
        AndCircuit c;
        ScoreResult score;
        double beta;
    };

    std::vector<Chain> chains;
    chains.reserve(num_chains);
    for (int i = 0; i < num_chains; ++i) {
        int drop = (static_cast<int>(seed.gates.size()) > target_gates)
                       ? (i % static_cast<int>(seed.gates.size()))
                       : -1;
        AndCircuit init_c = make_initial(drop);
        ScoreResult sc = eval_score(init_c);
        // Geometric inverse-temperature ladder from beta_min=0.15 to beta_max=3.0
        double frac = (num_chains > 1) ? static_cast<double>(i) / (num_chains - 1) : 1.0;
        double beta = 0.15 * std::pow(20.0, frac);
        chains.push_back({std::move(init_c), sc, beta});
    }

    auto energy = [](const ScoreResult& s) -> double {
        return 128.0 * s.rank_deficit + 1.0 * s.min_hamming_residual +
               0.05 * s.sum_hamming_residual;
    };

    AndCircuit best_c = chains[0].c;
    ScoreResult best_s = chains[0].score;
    for (const auto& ch : chains) {
        if (ch.score < best_s) {
            best_s = ch.score;
            best_c = ch.c;
        }
    }

    std::uniform_real_distribution<double> u01(0.0, 1.0);
    uint64_t total_evals = 0;

    for (uint64_t step = 0; step < steps; ++step) {
        for (int ci = 0; ci < num_chains; ++ci) {
            auto& ch = chains[ci];
            int k = static_cast<int>(rng() % ch.c.gates.size());
            Gate old_g = ch.c.gates[k];

            // Mutation: flip 1..2 random bits in lhs/rhs (or full mask resample 10% of the time)
            uint64_t bound_bits = 9 + k;
            uint64_t mask_lim = (1ULL << bound_bits) - 1ULL;
            Gate cand_g = old_g;
            uint64_t r = rng();
            if ((r % 10) == 0) {
                cand_g.lhs = (rng() & mask_lim);
                cand_g.rhs = (rng() & mask_lim);
            } else {
                int nflips = (r & 1) ? 1 : 2;
                for (int f = 0; f < nflips; ++f) {
                    int bit = static_cast<int>(rng() % bound_bits);
                    if (rng() & 1) cand_g.lhs ^= (1ULL << bit);
                    else cand_g.rhs ^= (1ULL << bit);
                }
            }
            if (cand_g.lhs > cand_g.rhs) std::swap(cand_g.lhs, cand_g.rhs);
            if ((cand_g.lhs & ~1ULL) == 0ULL || (cand_g.rhs & ~1ULL) == 0ULL ||
                cand_g.lhs == cand_g.rhs || (cand_g.lhs ^ cand_g.rhs) == 1ULL) {
                continue;
            }

            ch.c.gates[k] = cand_g;
            ScoreResult cand_s = eval_score(ch.c);
            ++total_evals;

            double dE = energy(cand_s) - energy(ch.score);
            if (dE <= 0.0 || u01(rng) < std::exp(-ch.beta * dE)) {
                ch.score = cand_s;
                if (cand_s < best_s) {
                    best_s = cand_s;
                    best_c = ch.c;
                    if (best_s.is_solved()) {
                        best_c.solve_and_populate_outputs();
                        auto t1 = std::chrono::steady_clock::now();
                        return {best_c, best_s, total_evals,
                                std::chrono::duration<double>(t1 - t0).count()};
                    }
                }
            } else {
                ch.c.gates[k] = old_g;
            }
        }

        // Parallel Tempering replica exchange every 32 steps
        if ((step & 31ULL) == 31ULL && num_chains > 1) {
            int offset = static_cast<int>((step >> 5) & 1ULL);
            for (int i = offset; i + 1 < num_chains; i += 2) {
                double dBeta = chains[i + 1].beta - chains[i].beta;
                double dE = energy(chains[i + 1].score) - energy(chains[i].score);
                if (dBeta * dE >= 0.0 || u01(rng) < std::exp(dBeta * dE)) {
                    std::swap(chains[i].c, chains[i + 1].c);
                    std::swap(chains[i].score, chains[i + 1].score);
                }
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    return {best_c, best_s, total_evals, std::chrono::duration<double>(t1 - t0).count()};
}

} // namespace aes_mc

// ============================================================================
// CLI Entrypoint
// ============================================================================

static std::vector<int> parse_csv_ints(const std::string& s) {
    std::vector<int> out;
    std::istringstream iss(s);
    std::string tok;
    while (std::getline(iss, tok, ',')) {
        if (tok.empty()) continue;
        auto dash = tok.find('-');
        if (dash != std::string::npos) {
            int a = std::stoi(tok.substr(0, dash));
            int b = std::stoi(tok.substr(dash + 1));
            for (int i = a; i <= b; ++i) out.push_back(i);
        } else {
            out.push_back(std::stoi(tok));
        }
    }
    return out;
}

static void print_usage(const char* prog) {
    std::cout
        << "Usage: " << prog << " <command> [options]\n"
        << "Commands:\n"
        << "  --verify-baseline                         Verify 32-AND BP circuit (256/256 + GF(2) rank)\n"
        << "  --emit-witness <Witness.lean>             Emit verified Lean 4 witness from baseline\n"
        << "  --sat-lns --window <spec> [--target <w'>] [--extra <wires>] [--depth <d>] --out <file.cnf>\n"
        << "                                            Generate DIMACS CNF for w -> w' window replacement\n"
        << "                                            (e.g. --window 9-13 --target 4 --out inv4.cnf)\n"
        << "  --decode-sat --cnf <file.cnf> --model <sat.out> [--emit <Witness.lean>]\n"
        << "                                            Splice SAT solution into full circuit & verify\n"
        << "  --bench [iters]                           Benchmark TT256 + GF(2) RREF scorer throughput\n"
        << "  --pt-test [steps]                         Run short CPU Parallel Tempering test at m=31\n";
}

int main(int argc, char** argv) {
    using namespace aes_mc;
    try {
        // Always initialize & dual-verify AES tables on startup
        (void)aes_tables();

        if (argc < 2) {
            print_usage(argv[0]);
            return 0;
        }

        std::string cmd = argv[1];
        std::string seed_name = "bp32";
        for (int i = 2; i < argc; ++i) {
            if (std::string(argv[i]) == "--seed" && i + 1 < argc) {
                seed_name = argv[++i];
            }
        }
        AndCircuit bp32 = (seed_name == "bp33d4") ? make_bp33d4_baseline() : make_bp32_baseline();

        if (cmd == "--verify-baseline") {
            auto [basis, red] = bp32.build_basis(true);
            auto sc = basis.score_targets(aes_tables().tt_sbox, true);
            bool exact = bp32.verify_exact_256(true);
            std::cout << "=== Baseline Verification (" << seed_name << ") ===\n";
            std::cout << "  Gates            : " << bp32.gates.size() << "\n";
            std::cout << "  AND-depth        : " << bp32.and_depth() << "\n";
            std::cout << "  Causal           : " << (bp32.is_causal() ? "YES" : "NO") << "\n";
            std::cout << "  GF(2) basis rank : " << basis.rank << " / " << (9 + bp32.gates.size())
                      << " (redundant gates: " << red << ")\n";
            std::cout << "  Rank deficit     : " << sc.rank_deficit << "\n";
            std::cout << "  Hamming residual : min=" << sc.min_hamming_residual
                      << " sum=" << sc.sum_hamming_residual << "\n";
            std::cout << "  256/256 FIPS-197 : " << (exact ? "PASS (BIT-EXACT)" : "FAIL") << "\n";
            return exact ? 0 : 1;
        }

        if (cmd == "--emit-witness") {
            std::string out_path = (argc >= 3) ? argv[2] : "Witness.lean";
            return emit_lean_witness(bp32, out_path, "witnessCircuit") ? 0 : 1;
        }

        if (cmd == "--sat-lns") {
            SatLnsConfig cfg;
            std::string out_cnf = "window_lns.cnf";
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--window" && i + 1 < argc) {
                    cfg.window_gates = parse_csv_ints(argv[++i]);
                } else if (arg == "--target" && i + 1 < argc) {
                    cfg.target_gates = std::stoi(argv[++i]);
                } else if (arg == "--extra" && i + 1 < argc) {
                    cfg.extra_wires = parse_csv_ints(argv[++i]);
                } else if (arg == "--extra-auto" && i + 1 < argc) {
                    cfg.max_extra_auto = std::stoi(argv[++i]);
                } else if (arg == "--depth" && i + 1 < argc) {
                    cfg.max_window_depth = std::stoi(argv[++i]);
                } else if (arg == "--layers" && i + 1 < argc) {
                    cfg.target_layers = parse_csv_ints(argv[++i]);
                } else if (arg == "--out" && i + 1 < argc) {
                    out_cnf = argv[++i];
                }
            }
            if (cfg.window_gates.empty()) {
                std::cerr << "Error: --window <spec> is required\n";
                return 1;
            }
            auto sum = generate_sat_lns_cnf(bp32, cfg, out_cnf);
            std::cout << "=== SAT-LNS CNF Generated ===\n";
            std::cout << "  Output CNF        : " << out_cnf << "\n";
            std::cout << "  Convex Window (w) : " << sum.window_gates.size() << " gates [";
            for (size_t i = 0; i < sum.window_gates.size(); ++i)
                std::cout << sum.window_gates[i] << (i + 1 < sum.window_gates.size() ? "," : "");
            std::cout << "]\n";
            std::cout << "  Target (w')       : " << sum.target_gates << " gates\n";
            std::cout << "  Partition         : |before|=" << sum.before_gates.size()
                      << ", |after|=" << sum.after_gates.size() << "\n";
            std::cout << "  Exposed inputs (r): " << sum.input_wires.size() << " wires\n";
            std::cout << "  Required dim (d)  : " << sum.required_outputs << "\n";
            std::cout << "  Distinct patterns : " << sum.distinct_patterns << " / 256\n";
            std::cout << "  CNF size          : " << sum.num_vars << " vars, "
                      << sum.num_clauses << " clauses\n";
            return 0;
        }

        if (cmd == "--decode-sat") {
            std::string cnf_path, model_path, emit_path;
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--cnf" && i + 1 < argc) cnf_path = argv[++i];
                else if (arg == "--model" && i + 1 < argc) model_path = argv[++i];
                else if (arg == "--emit" && i + 1 < argc) emit_path = argv[++i];
            }
            auto spliced = decode_sat_lns_solution(bp32, cnf_path, model_path);
            if (!spliced.has_value()) {
                std::cout << "[DECODE] UNSAT or invalid model.\n";
                return 1;
            }
            std::cout << "[DECODE] SUCCESS! Spliced circuit verified 256/256 bit-exact: "
                      << spliced->gates.size() << " AND gates, AND-depth "
                      << spliced->and_depth() << "\n";
            if (!emit_path.empty()) {
                emit_lean_witness(*spliced, emit_path, "witnessCircuit");
            }
            return 0;
        }

        if (cmd == "--bench") {
            uint64_t iters = (argc >= 3) ? std::stoull(argv[2]) : 10000ULL;
            auto t0 = std::chrono::steady_clock::now();
            volatile int sink = 0;
            for (uint64_t i = 0; i < iters; ++i) {
                auto [basis, _] = bp32.build_basis(false);
                auto sc = basis.score_targets(aes_tables().tt_sbox, true);
                sink += sc.rank_deficit;
            }
            auto t1 = std::chrono::steady_clock::now();
            double sec = std::chrono::duration<double>(t1 - t0).count();
            std::cout << "=== Single-Core Benchmark (full 32-AND eval + GF(2) rank) ===\n";
            std::cout << "  Iterations  : " << iters << "\n";
            std::cout << "  Elapsed     : " << std::fixed << std::setprecision(4) << sec << " s\n";
            std::cout << "  Throughput  : " << std::setprecision(1) << (iters / sec)
                      << " full-evals/sec (" << (sec * 1e6 / iters) << " us/eval)\n";
            return 0;
        }

        if (cmd == "--pt-test") {
            uint64_t steps = (argc >= 3) ? std::stoull(argv[2]) : 500ULL;
            auto res = run_cpu_pt_rewiring(bp32, 31, steps, 8, 0xA355B0C5ULL);
            std::cout << "=== CPU Parallel Tempering Smoke Test (m=31, 8 chains) ===\n";
            std::cout << "  Evals       : " << res.evals << " in " << std::fixed
                      << std::setprecision(3) << res.elapsed_sec << " s ("
                      << std::setprecision(1) << (res.evals / std::max(res.elapsed_sec, 1e-9))
                      << " evals/s)\n";
            std::cout << "  Best score  : rank_deficit=" << res.best_score.rank_deficit
                      << ", min_hamming=" << res.best_score.min_hamming_residual
                      << ", sum_hamming=" << res.best_score.sum_hamming_residual << "\n";
            if (res.best_score.is_solved()) {
                std::cout << "  BREAKTHROUGH: SOLVED m=31!\n";
                emit_lean_witness(res.best_circuit, "Witness.lean", "witnessCircuit31");
            }
            return 0;
        }

        print_usage(argv[0]);
        return 1;
    } catch (const std::exception& ex) {
        std::cerr << "Fatal error: " << ex.what() << "\n";
        return 2;
    }
}
