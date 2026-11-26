#!/usr/bin/env python3
"""
anf_gf16_lns.py — Joint GF(2^4) Output-Layer Compression (15 -> 14, 15 -> 13!)
via Exact Quadratic ANF Monomial SAT + Partial-Freeze LNS.

Target: Compute ALL 8 bits of (A * D, B * D) in GF(2^4) over 12 inputs (A:4, B:4, D:4)
modulo ALL 9 ALREADY-COMPUTED Layer-1 A*B gates (g0..g8, completely free at 0 AND / 0 depth!).

Current record (Witness29 / Witness30Depth4):
  15 ANDs = 3 independent 5-AND GF(2^2) blocks (pair0 + pair1 + pair2).
  If we beat 15 -> 14 (or 13!), we immediately achieve:
    - MC(AES S-box) <= 28 (depth 5)
    - MC_{depth <= 4}(AES S-box) <= 29 (depth 4)!

Strategy:
  1. Exact 66-monomial quadratic ANF representation on n=12 inputs (a3..a0, b3..b0, d3..d0),
     with 9 free Layer-1 A*B quadratic monomial vectors (g0..g8).
  2. Partial-Freeze LNS: freeze `k_keep` gates from the current 15-AND solution (e.g., 7..9 gates)
     as additional fixed quadratic monomials, and ask CaDiCaL / CryptoMiniSat to synthesize
     the remaining `w -> w - 1` gates jointly across ALL 8 outputs of (A*D, B*D) and ALL 12 inputs!
  3. Also test full-free 14-AND synthesis and cross-pair 10 -> 9 (2 pairs jointly).
"""

import concurrent.futures
import itertools
import random
import time
from typing import List, Tuple

import pycryptosat
from pysat.solvers import Cadical195


# ============================================================================
# 1. Exact GF(2^4) Normal-Basis Algebra on 12 Variables (a3,a2,a1,a0, b3,b2,b1,b0, d3,d2,d1,d0)
# ============================================================================
# Indices:
#   0..3  : A = (a3, a2, a1, a0)  where A_hi = (a3,a2) = (0,1), A_lo = (a1,a0) = (2,3)
#   4..7  : B = (b3, b2, b1, b0)  where B_hi = (b3,b2) = (4,5), B_lo = (b1,b0) = (6,7)
#   8..11 : D = (d3, d2, d1, d0)  where D_hi = (d3,d2) = (8,9), D_lo = (d1,d0) = (10,11)

N_VARS = 12
PAIRS = [(i, j) for i in range(N_VARS) for j in range(i + 1, N_VARS)]
PIDX = {p: idx for idx, p in enumerate(PAIRS)}
NUM_MONOS = len(PAIRS)  # 66


def gate_monomial_vec(l_mask: int, r_mask: int) -> int:
    """Return 66-bit int of quadratic ANF coefficients of (XOR_{i in l} x_i) & (XOR_{j in r} x_j)."""
    v = 0
    for idx, (i, j) in enumerate(PAIRS):
        c = (((l_mask >> i) & 1) & ((r_mask >> j) & 1)) ^ (((l_mask >> j) & 1) & ((r_mask >> i) & 1))
        if c:
            v |= (1 << idx)
    return v


def mul2_monos(u1: int, u0: int, v1: int, v0: int) -> Tuple[int, int]:
    """
    Normal-basis GF(2^2) product of linear masks (u1, u0) and (v1, v0).
    Returns (c1_mono, c0_mono) as 66-bit quadratic monomial vectors:
      p0 = u1 & v1, p1 = u0 & v0, p2 = (u1^u0) & (v1^v0)
      c1 = p2 ^ p0, c0 = p2 ^ p1
    """
    p0 = gate_monomial_vec(u1, v1)
    p1 = gate_monomial_vec(u0, v0)
    p2 = gate_monomial_vec(u1 ^ u0, v1 ^ v0)
    return (p2 ^ p0, p2 ^ p1)


def mul4_monos(A_masks: Tuple[int, int, int, int], B_masks: Tuple[int, int, int, int]) -> List[int]:
    """Normal-basis GF(2^4) product of 4-bit tuples (x3,x2,x1,x0) -> 4 66-bit monomial vectors."""
    a3, a2, a1, a0 = A_masks
    b3, b2, b1, b0 = B_masks
    hi1, hi0 = mul2_monos(a3, a2, b3, b2)
    lo1, lo0 = mul2_monos(a1, a0, b1, b0)
    m1, m0 = mul2_monos(a3 ^ a1, a2 ^ a0, b3 ^ b1, b2 ^ b0)
    # Scale by N = W^2 in GF(2^2): (m1, m0) -> (m1 ^ m0, m1)
    p1, p0 = m1 ^ m0, m1
    return [hi1 ^ p1, hi0 ^ p0, lo1 ^ p1, lo0 ^ p0]


A_M = (1 << 0, 1 << 1, 1 << 2, 1 << 3)
B_M = (1 << 4, 1 << 5, 1 << 6, 1 << 7)
D_M = (1 << 8, 1 << 9, 1 << 10, 1 << 11)

# 8 target quadratic monomial vectors: (A*D)[0..3] and (B*D)[0..3]
TARGETS_8 = mul4_monos(A_M, D_M) + mul4_monos(B_M, D_M)

# 9 FREE Layer-1 A*B gates (g0..g8)
FREE_AB_GATES = [
    (A_M[0], B_M[0]), (A_M[1], B_M[1]), (A_M[0] ^ A_M[1], B_M[0] ^ B_M[1]),
    (A_M[2], B_M[2]), (A_M[3], B_M[3]), (A_M[2] ^ A_M[3], B_M[2] ^ B_M[3]),
    (A_M[0] ^ A_M[2], B_M[0] ^ B_M[2]), (A_M[1] ^ A_M[3], B_M[1] ^ B_M[3]),
    (A_M[0] ^ A_M[1] ^ A_M[2] ^ A_M[3], B_M[0] ^ B_M[1] ^ B_M[2] ^ B_M[3]),
]
FREE_AB_MONOS = [gate_monomial_vec(l, r) for l, r in FREE_AB_GATES]


def make_15and_baseline() -> List[Tuple[int, int]]:
    """
    Build the exact 15-AND solution (3 x our 5-AND GF(2^2) identity) on the 12 variables!
    """
    def apply_5id(a1, a0, b1, b0, d1, d0):
        return [
            (a1 ^ b0 ^ d1, b1 ^ b0 ^ d1 ^ d0),
            (b1 ^ d1, a0 ^ b1 ^ b0 ^ d0),
            (a0 ^ b0 ^ d0, a0 ^ b1 ^ d1 ^ d0),
            (a1 ^ a0 ^ b1 ^ b0 ^ d1, b0 ^ d0),
            (b0 ^ d1 ^ d0, a1 ^ b1 ^ b0 ^ d0),
        ]
    g_hi = apply_5id(A_M[0], A_M[1], B_M[0], B_M[1], D_M[0], D_M[1])
    g_lo = apply_5id(A_M[2], A_M[3], B_M[2], B_M[3], D_M[2], D_M[3])
    g_md = apply_5id(
        A_M[0] ^ A_M[2], A_M[1] ^ A_M[3],
        B_M[0] ^ B_M[2], B_M[1] ^ B_M[3],
        D_M[0] ^ D_M[2], D_M[1] ^ D_M[3],
    )
    return g_hi + g_lo + g_md


BASE15_GATES = make_15and_baseline()
BASE15_MONOS = [gate_monomial_vec(l, r) for l, r in BASE15_GATES]


def verify_span_8(gate_monos: List[int]) -> bool:
    """Verify TARGETS_8 all lie in GF(2) span of FREE_AB_MONOS + gate_monos."""
    pivs = {}
    for v in FREE_AB_MONOS + gate_monos:
        while v:
            hb = v.bit_length() - 1
            if hb in pivs:
                v ^= pivs[hb]
            else:
                pivs[hb] = v
                break
    for t in TARGETS_8:
        v = t
        while v:
            hb = v.bit_length() - 1
            if hb in pivs:
                v ^= pivs[hb]
            else:
                return False
    return True


assert verify_span_8(BASE15_MONOS), "15-AND baseline failed GF(2) span check!"


# ============================================================================
# 2. Exact Quadratic ANF SAT Solver with Partial-Freeze + GF(2) Quotient Reduction!
# ============================================================================

def solve_anf_quotient(name: str, frozen_indices: List[int], target_new_m: int,
                       backend: str = "cadical", timeout_s: float = 30.0) -> dict:
    """
    KEY OPTIMIZATION — EXACT GF(2) QUOTIENT REDUCTION!!
    Let F_span = span_{GF(2)}(FREE_AB_MONOS U {BASE15_MONOS[i] : i in frozen_indices}).
    Instead of introducing `c_free[j][f]` variables for all 9 + |frozen| free vectors,
    we compute the EXACT RREF quotient basis of F_span inside GF(2)^66!
    If dim(F_span) = K (e.g. 9 + 9 = 18), then:
      - Every monomial vector v in GF(2)^66 reduces linearly modulo F_span to a vector
        in the (66 - K)-dimensional complement (ONLY 66 - K = 48 coordinates, ZERO c_free vars!!)!
      - Moreover, any target t_j that ALREADY reduces to 0 mod F_span DROPS OUT COMPLETELY!
      - We extract a linearly independent basis Q_rem of the remaining `d_rem` targets (d_rem <= 8)!
    This eliminates HUNDREDS of selector variables and ~30% of all monomial equations with 100% exactness!
    """
    t0 = time.perf_counter()

    # 1. Build RREF of F_span in GF(2)^66
    free_vecs = list(FREE_AB_MONOS) + [BASE15_MONOS[i] for i in frozen_indices]
    pivs = {}  # bit_pos -> vec
    for v in free_vecs:
        for b in sorted(pivs.keys(), reverse=True):
            if (v >> b) & 1:
                v ^= pivs[b]
        if v:
            hb = v.bit_length() - 1
            for b in list(pivs.keys()):
                if (pivs[b] >> hb) & 1:
                    pivs[b] ^= v
            pivs[hb] = v

    piv_bits = set(pivs.keys())
    # Non-pivot coordinates (basis of quotient space GF(2)^66 / F_span)
    q_coords = [c for c in range(NUM_MONOS) if c not in piv_bits]

    # Precompute quotient projection of every unit monomial e_p (p in 0..65) onto q_coords!
    # For non-pivot p: e_p projects to {p}.
    # For pivot bit p = hb: since pivs[hb] = e_hb ^ (sum of non-pivot bits), e_hb == (pivs[hb] ^ e_hb) mod F_span!
    # Therefore, for each quotient coordinate c in q_coords, the c-th coordinate of (v mod F_span)
    # is simply: v_c  XOR  XOR_{hb in piv_bits : (pivs[hb] >> c) & 1} v_hb !!
    q_support: List[List[int]] = []
    for c in q_coords:
        sup = [c]
        for hb, pv in pivs.items():
            if (pv >> c) & 1:
                sup.append(hb)
        q_support.append(sup)

    def proj_vec(v: int) -> List[int]:
        out = []
        for sup in q_support:
            bit = 0
            for p in sup:
                bit ^= (v >> p) & 1
            out.append(bit)
        return out

    # Reduce TARGETS_8 modulo F_span and extract linearly independent remainder targets Q_rem
    rem_pivs = {}
    q_targets: List[List[int]] = []
    for t in TARGETS_8:
        v = t
        for hb in sorted(pivs.keys(), reverse=True):
            if (v >> hb) & 1:
                v ^= pivs[hb]
        # Check independence among remainders
        chk = v
        for hb in sorted(rem_pivs.keys(), reverse=True):
            if (chk >> hb) & 1:
                chk ^= rem_pivs[hb]
        if chk:
            rem_pivs[chk.bit_length() - 1] = chk
            q_targets.append(proj_vec(v))

    d_rem = len(q_targets)
    Q_dim = len(q_coords)
    m = target_new_m

    # Which original monomials p in 0..65 actually appear in q_support? (All 66 typically)
    use_cms = (backend == "cms")
    solver = pycryptosat.Solver() if use_cms else Cadical195()
    nv = 0
    nc = 0

    def new_v():
        nonlocal nv
        nv += 1
        return nv

    def add_cl(cl):
        nonlocal nc
        solver.add_clause(cl)
        nc += 1

    def add_xor(lits, rhs):
        nonlocal nc
        pos = []
        rv = rhs
        for lit in lits:
            if lit < 0:
                pos.append(-lit)
                rv = not rv
            else:
                pos.append(lit)
        if not pos:
            if rv:
                add_cl([])
            return
        if len(pos) == 1:
            add_cl([pos[0] if rv else -pos[0]])
            return
        if use_cms:
            solver.add_xor_clause(pos, rv)
            nc += 1
        else:
            cur = list(pos)
            while len(cur) > 2:
                nxt = []
                for idx in range(0, len(cur) - 1, 2):
                    z = new_v()
                    x, y = cur[idx], cur[idx + 1]
                    add_cl([-z, -x, -y]); add_cl([-z, x, y]); add_cl([z, -x, y]); add_cl([z, x, -y])
                    nxt.append(z)
                if len(cur) & 1:
                    nxt.append(cur[-1])
                cur = nxt
            a0, b0 = cur[0], cur[1]
            if rv:
                add_cl([a0, b0]); add_cl([-a0, -b0])
            else:
                add_cl([-a0, b0]); add_cl([a0, -b0])

    def mk_and(x, y):
        z = new_v()
        add_cl([-z, x]); add_cl([-z, y]); add_cl([z, -x, -y])
        return z

    def mk_xor2(x, y):
        z = new_v()
        if use_cms:
            add_xor([z, x, y], False)
        else:
            add_cl([-z, -x, -y]); add_cl([-z, x, y]); add_cl([z, -x, y]); add_cl([z, x, -y])
        return z

    def mk_xor_var(lits):
        if len(lits) == 1:
            return lits[0]
        if use_cms:
            z = new_v()
            add_xor([z] + lits, False)
            return z
        cur = list(lits)
        while len(cur) > 1:
            nxt = [mk_xor2(cur[i], cur[i + 1]) for i in range(0, len(cur) - 1, 2)]
            if len(cur) & 1:
                nxt.append(cur[-1])
            cur = nxt
        return cur[0]

    def assert_lex_lt(A, B):
        eq = 0
        trigs = []
        for i in range(len(A) - 1, -1, -1):
            add_cl([-A[i], B[i]] if eq == 0 else [-eq, -A[i], B[i]])
            t = mk_and(-A[i], B[i])
            if eq:
                t = mk_and(eq, t)
            trigs.append(t)
            if i > 0:
                ei = -mk_xor2(A[i], B[i])
                eq = ei if eq == 0 else mk_and(eq, ei)
        add_cl(trigs)

    # Gate selector vars: a[k][0..11], b[k][0..11], c[j][0..m-1]
    a = [[new_v() for _ in range(N_VARS)] for _ in range(m)]
    b = [[new_v() for _ in range(N_VARS)] for _ in range(m)]
    c = [[new_v() for _ in range(m)] for _ in range(d_rem)]

    # Symmetry breaking: non-zero, a[k] < b[k], and (a[k], b[k]) < (a[k+1], b[k+1])
    for k in range(m):
        add_cl(a[k]); add_cl(b[k])
        assert_lex_lt(a[k], b[k])
    for k in range(m - 1):
        assert_lex_lt(a[k] + b[k], a[k + 1] + b[k + 1])

    # Raw monomials M_raw[k][p] (p in 0..65) and quotient-projected monomials M_q[k][q] (q in 0..Q_dim-1)
    M_q = [[0] * Q_dim for _ in range(m)]
    for k in range(m):
        M_raw = [mk_xor2(mk_and(a[k][i], b[k][j]), mk_and(a[k][j], b[k][i])) for (i, j) in PAIRS]
        for q_i, sup in enumerate(q_support):
            M_q[k][q_i] = mk_xor_var([M_raw[p] for p in sup])

    # Quotient output equations: XOR_{k} (c[j][k] & M_q[k][q_i]) == q_targets[j][q_i]
    for j in range(d_rem):
        for q_i in range(Q_dim):
            terms = [mk_and(c[j][k], M_q[k][q_i]) for k in range(m)]
            add_xor(terms, q_targets[j][q_i] == 1)

    deadline = t0 + timeout_s
    sat = None
    cms_sol = None
    cad_model = None
    try:
        while time.perf_counter() < deadline:
            if use_cms:
                sat, cms_sol = solver.solve(time_limit=max(0.05, deadline - time.perf_counter()), confl_limit=50000)
            else:
                solver.conf_budget(50000)
                sat = solver.solve_limited(expect_interrupt=True)
            if sat is not None:
                if sat is True and not use_cms:
                    cad_model = solver.get_model()
                break
    finally:
        if not use_cms:
            solver.delete()

    status = "SAT" if sat is True else ("UNSAT" if sat is False else "TIMEOUT")
    new_gates = None
    if sat is True:
        mod = {i for i in range(1, len(cms_sol)) if cms_sol[i]} if use_cms else {l for l in cad_model if l > 0}
        new_gates = []
        for k in range(m):
            lm = sum(1 << i for i in range(N_VARS) if a[k][i] in mod)
            rm = sum(1 << i for i in range(N_VARS) if b[k][i] in mod)
            new_gates.append((lm, rm))
        full_gates = [BASE15_GATES[i] for i in frozen_indices] + new_gates
        assert verify_span_8([gate_monomial_vec(l, r) for l, r in full_gates]), "Quotient SAT failed verification!"

    return {
        "name": name, "frozen": len(frozen_indices), "w": 15 - len(frozen_indices),
        "m": m, "d_rem": d_rem, "Q_dim": Q_dim, "backend": backend,
        "status": status, "nv": nv, "nc": nc, "elapsed": time.perf_counter() - t0,
        "new_gates": new_gates, "frozen_indices": frozen_indices,
    }


def main():
    rng = random.Random(2026)

    def calc_d_rem(frozen_indices):
        free_vecs = list(FREE_AB_MONOS) + [BASE15_MONOS[i] for i in frozen_indices]
        pivs = {}
        for v in free_vecs:
            for b in sorted(pivs.keys(), reverse=True):
                if (v >> b) & 1: v ^= pivs[b]
            if v: pivs[v.bit_length() - 1] = v
        rem_pivs = {}
        for t in TARGETS_8:
            v = t
            for b in sorted(pivs.keys(), reverse=True):
                if (v >> b) & 1: v ^= pivs[b]
            for b in sorted(rem_pivs.keys(), reverse=True):
                if (v >> b) & 1: v ^= rem_pivs[b]
            if v: rem_pivs[v.bit_length() - 1] = v
        return len(rem_pivs)

    jobs = []
    # 1. Sanity check: freeze pair0+pair1 (10 gates), replace pair2 (5 -> 5, d_rem=4) -> MUST BE SAT!
    jobs.append(("sanity_5to5", list(range(10)), 5, "cadical", 20.0))

    # 2. Rank-valid (d_rem <= m) cross-pair windows:
    #    - pair0 (0..4) + 1 gate from pair1 or pair2 (w=6 -> 5, d_rem=5!)
    #    - pair0 (0..4) + 2 gates from pair1/pair2 (w=7 -> 6, d_rem=6!)
    #    - pair0 (0..4) + 3 gates from pair2 (w=8 -> 7, d_rem=6 or 7!)
    #    - pair2 (10..14) + 1..3 gates from pair0/pair1 (pair2 is shared across BOTH hi & lo!)
    candidates = [
        ("p0_plus_p2a_6to5", [0,1,2,3,4, 10], 5),
        ("p0_plus_p2b_6to5", [0,1,2,3,4, 12], 5),
        ("p0_plus_p1a_6to5", [0,1,2,3,4, 5],  5),
        ("p2_plus_p0a_6to5", [10,11,12,13,14, 0], 5),
        ("p2_plus_p1a_6to5", [10,11,12,13,14, 5], 5),
        ("p0_plus_p2_7to6",  [0,1,2,3,4, 10,11], 6),
        ("p0_plus_p12_7to6", [0,1,2,3,4, 5,10],  6),
        ("p2_plus_p01_7to6", [10,11,12,13,14, 0,5], 6),
        ("p0_plus_p2_8to7",  [0,1,2,3,4, 10,11,12], 7),
        ("p0_p1_10to9_cms",  [0,1,2,3,4, 5,6,7,8,9], 9),
    ]
    for cname, unfr, tgt_m in candidates:
        fr = [i for i in range(15) if i not in unfr]
        dr = calc_d_rem(fr)
        if dr <= tgt_m:
            jobs.append((cname + "_cad", fr, tgt_m, "cadical", 25.0))
            if tgt_m >= 6:
                jobs.append((cname + "_cms", fr, tgt_m, "cms", 25.0))
        else:
            print(f"  [skip] {cname}: d_rem={dr} > target={tgt_m}")

    print(f"=== Joint GF(2^4) Output-Layer Quotient-ANF LNS ({len(jobs)} rank-valid jobs targeting MC <= 28!) ===", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=12) as ex:
        futs = [ex.submit(solve_anf_quotient, *j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            print(
                f"  [{r['status']:7s}] {r['name']:18s} | {r['w']:2d}->{r['m']} (d_rem={r['d_rem']}, Q={r['Q_dim']:2d}, "
                f"{r['backend']:7s}) | {r['nv']:5d}v/{r['nc']:6d}c | {r['elapsed']:6.2f}s",
                flush=True,
            )
            if r["status"] == "SAT" and r["m"] < r["w"]:
                print(f"  >>> BREAKTHROUGH! {15 - r['w'] + r['m']}-AND OUTPUT LAYER FOUND!! <<<")
                print(f"      frozen={r['frozen_indices']}, new_gates={r['new_gates']}")


if __name__ == "__main__":
    main()
