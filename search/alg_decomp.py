#!/usr/bin/env python3
"""
alg_decomp.py — Strategy #3: Non-Tower Algebraic Decomposition Search for x^254 in GF(2^8).

Analyzes:
  1. Exact ANF degree & degree-layer subspace ranks of all degree-3 bijective power maps
     (x^7, x^11, x^13, x^19, x^37) and quadratic power maps (x^3, x^5, x^9, x^17) in GF(2^8),
     establishing tight algebraic lower bounds for power-map chains like x^13 o x^19 ~ x^254.
  2. Non-tower quadratic-bijection pre-whiteners Q (Feistel, Lai-Massey, Chi-like 8-AND maps):
     searches for cheap depth-1 bijections Q (8..12 ANDs) that reduce the algebraic degree
     or high-degree monomial rank of R = inv o Q^(-1) (and Q_out o inv o Q_in^(-1)).
"""

import random
import time
from typing import List, Tuple

# GF(2^8) mod x^8 + x^4 + x^3 + x + 1 (0x11B)
def gf_mul(a: int, b: int) -> int:
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return r

def gf_pow(a: int, e: int) -> int:
    if a == 0:
        return 0
    r = 1
    base = a
    while e > 0:
        if e & 1:
            r = gf_mul(r, base)
        base = gf_mul(base, base)
        e >>= 1
    return r

INV_LUT = [gf_pow(x, 254) for x in range(256)]

def mobius_anf(tt_bits: List[int]) -> List[int]:
    f = list(tt_bits)
    for i in range(8):
        step = 1 << i
        for m in range(256):
            if m & step:
                f[m] ^= f[m ^ step]
    return f

def sbox_anf_profile(lut: List[int]):
    """Compute max degree and exact GF(2) rank of monomials at each degree k=1..7."""
    anfs = []
    for b in range(8):
        bits = [(lut[x] >> b) & 1 for x in range(256)]
        anfs.append(mobius_anf(bits))
    max_deg = 0
    deg_ranks = {}
    for deg in range(1, 9):
        monos = [m for m in range(256) if m.bit_count() == deg]
        # Build 8 vectors restricted to degree-`deg` monomials
        vecs = []
        for b in range(8):
            v = 0
            for idx, m in enumerate(monos):
                if anfs[b][m]:
                    v |= (1 << idx)
            if v:
                max_deg = max(max_deg, deg)
            vecs.append(v)
        # GF(2) rank
        pivs = {}
        for v in vecs:
            while v:
                hb = v.bit_length() - 1
                if hb in pivs:
                    v ^= pivs[hb]
                else:
                    pivs[hb] = v
                    break
        deg_ranks[deg] = len(pivs)
    return max_deg, deg_ranks

def analyze_power_maps():
    print("=== Strategy #3a: Exact ANF Degree & Subspace-Rank Profile of GF(2^8) Power Maps ===")
    print(f"  {'Map':8s} | {'Bij?':4s} | {'MaxDeg':6s} | {'Rank by degree [1..7]':35s} | {'MC Lower Bound Notes'}")
    for e in [3, 5, 9, 17, 7, 11, 13, 19, 37, 254]:
        lut = [gf_pow(x, e) for x in range(256)]
        bij = (len(set(lut)) == 256)
        md, dr = sbox_anf_profile(lut)
        r_str = " ".join(f"d{k}:{dr[k]}" for k in range(1, 8) if dr[k] > 0)
        # Algebraic lower bound on AND gates:
        #   - Every linearly independent highest-degree component needs >= 1 AND gate of that degree
        #   - Plus >= 1 quadratic gate to feed cubic gates (if deg >= 3)
        #   - For deg-2 map with output rank R2, MC >= R2 (tighter: bilinear/quadratic rank)
        note = ""
        if md == 2:
            note = f"depth=1, out_rank={dr[2]} (x^17=9 ANDs)"
        elif md == 3:
            note = f"depth>=2, cubic_rank={dr[3]} (need >=8 cubic ANDs + quad layer!)"
        elif e == 254:
            note = f"full inv: deg-7 rank={dr[7]} (BP=32 ANDs, d=5; BDM=33 ANDs, d=4)"
        print(f"  x^{e:<5d} | {'YES' if bij else 'no ':4s} | {md:6d} | {r_str:35s} | {note}")

def random_feistel_quad_bij(rng: random.Random) -> Tuple[List[int], List[int]]:
    """
    Construct a cheap depth-1 quadratic bijection Q on 8 bits:
      Split 8 bits via random invertible linear map L into (u:4, v:4),
      then (u, v) -> (u, v ^ F(u)) where F is a random quadratic 4->4 map (uses <= 4..6 ANDs!).
    Since F depends only on u, Q is an involution (Q^-1 = Q in that basis), cost <= 6 ANDs, depth 1!
    """
    # Random invertible 8x8 binary matrix L
    while True:
        rows = [rng.randrange(1, 256) for _ in range(8)]
        # Check rank
        pivs = {}
        ok = True
        for r in rows:
            v = r
            while v:
                hb = v.bit_length() - 1
                if hb in pivs:
                    v ^= pivs[hb]
                else:
                    pivs[hb] = v
                    break
            else:
                ok = False
                break
        if ok:
            break

    # Random 4-bit quadratic map F(u): 4 outputs, each a random XOR of u_i & u_j (0<=i<j<4)
    quad_pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]  # 6 pairs
    f_masks = [rng.randrange(0, 64) for _ in range(4)]

    # Build Q(x) and Q^-1(x)
    def apply_L(x: int) -> int:
        y = 0
        for i in range(8):
            if (x & rows[i]).bit_count() & 1:
                y |= (1 << i)
        return y

    L_lut = [apply_L(x) for x in range(256)]
    Linv_lut = [0] * 256
    for x, y in enumerate(L_lut):
        Linv_lut[y] = x

    Q = [0] * 256
    Qinv = [0] * 256
    for x in range(256):
        z = L_lut[x]
        u = z & 0xF
        v = (z >> 4) & 0xF
        f_val = 0
        for ob in range(4):
            bit = 0
            for pi, (a, b) in enumerate(quad_pairs):
                if (f_masks[ob] >> pi) & 1:
                    bit ^= ((u >> a) & 1) & ((u >> b) & 1)
            f_val |= (bit << ob)
        z2 = u | ((v ^ f_val) << 4)
        Q[x] = Linv_lut[z2]
        Qinv[Q[x]] = x
    return Q, Qinv

def search_quad_prewhiteners(trials: int = 400):
    print(f"\n=== Strategy #3b: Non-Tower Quadratic Feistel Pre-Whitener Scan ({trials} trials) ===")
    rng = random.Random(2026)
    best_deg = 7
    best_d7_rank = 8
    best_d6_rank = 8
    t0 = time.perf_counter()
    for t in range(trials):
        Q, Qinv = random_feistel_quad_bij(rng)
        # Check R1 = INV o Qinv and R2 = Q o INV
        for tag, R in [("inv o Q^-1", [INV_LUT[Qinv[x]] for x in range(256)]),
                       ("Q o inv",    [Q[INV_LUT[x]] for x in range(256)])]:
            md, dr = sbox_anf_profile(R)
            if md < best_deg or (md == best_deg and dr[7] < best_d7_rank):
                best_deg = md
                best_d7_rank = dr[7]
                best_d6_rank = dr[6]
                print(f"  [trial {t:4d}] {tag:10s}: max_deg={md}, d7_rank={dr[7]}, d6_rank={dr[6]}, d5_rank={dr[5]}")
    # Also check 8-AND Chi-like cyclic map y_i = x_i ^ (~x_{i+1} & x_{i+2}) (bijective on odd n; on 8-bit use 7+1 or 5+3 split!)
    # Split 8 bits into 5-bit Keccak-chi (5 ANDs, bijective!) + 3-bit chi (3 ANDs, bijective!) = 8 ANDs, depth 1!
    chi53 = []
    for x in range(256):
        lo = x & 0x1F
        hi = (x >> 5) & 0x7
        lo2 = 0
        for i in range(5):
            b = ((lo >> i) & 1) ^ ((1 ^ ((lo >> ((i + 1) % 5)) & 1)) & ((lo >> ((i + 2) % 5)) & 1))
            lo2 |= (b << i)
        hi2 = 0
        for i in range(3):
            b = ((hi >> i) & 1) ^ ((1 ^ ((hi >> ((i + 1) % 3)) & 1)) & ((hi >> ((i + 2) % 3)) & 1))
            hi2 |= (b << i)
        chi53.append(lo2 | (hi2 << 5))
    assert len(set(chi53)) == 256
    chi53_inv = [0] * 256
    for x, y in enumerate(chi53):
        chi53_inv[y] = x
    md_c, dr_c = sbox_anf_profile([INV_LUT[chi53_inv[x]] for x in range(256)])
    print(f"  [Chi(5)+Chi(3) 8-AND] inv o Chi^-1: max_deg={md_c}, d7_rank={dr_c[7]}, d6_rank={dr_c[6]}")
    print(f"  Completed {trials} Feistel trials in {time.perf_counter()-t0:.2f}s | Best: deg={best_deg}, d7_rank={best_d7_rank}, d6_rank={best_d6_rank}")

if __name__ == "__main__":
    analyze_power_maps()
    search_quad_prewhiteners(400)
