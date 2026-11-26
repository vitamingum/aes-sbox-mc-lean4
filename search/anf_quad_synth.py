#!/usr/bin/env python3
"""
anf_quad_synth.py — Exact Quadratic ANF Monomial SAT Synthesis (Zero Truth-Table Blowup!)

For any depth-1 quadratic map f : GF(2)^n -> GF(2)^d:
  Each AND gate t_k = (XOR_i a_{k,i} x_i) & (XOR_j b_{k,j} x_j) has EXACT quadratic ANF
  coefficient on monomial x_i x_j (i < j):
      M[k, i, j] = (a[k,i] & b[k,j]) ^ (a[k,j] & b[k,i])
  and linear terms are free over XOR!
  Therefore, exact functional equivalence across ALL 2^n inputs reduces to ONLY C(n,2)
  bilinear-monomial equations per output bit (15 equations for n=6, 28 for n=8) —
  100% exact on all 256 inputs in ONE shot with zero CEGAR loop!
"""

import concurrent.futures
import time
from typing import List, Tuple

import pycryptosat
from pysat.solvers import Cadical195

from cegar_lns import BP33D4_GATES, ONE_TT, eval_circuit, eval_mask_tt, solve_outputs, GF2Span
from power_synth import gf_pow


def extract_quad_anf_from_tt(n_vars: int, in_tts: List[int], out_tts: List[int]) -> List[List[int]]:
    """
    Given n_vars independent input truth tables (each 256-bit int) and d target output truth
    tables that are purely quadratic functions of `in_tts`, recover the EXACT d x C(n,2)
    quadratic ANF coefficient matrix!
    Works by finding a 2^n-pattern table (or solving linear system over the 1 + n + C(n,2)
    monomials directly in GF(2)^256!).
    """
    pairs = [(i, j) for i in range(n_vars) for j in range(i + 1, n_vars)]
    # Build basis of [1, x_0..x_{n-1}, x_i & x_j ...] in GF(2)^256
    mono_tts = [ONE_TT] + list(in_tts) + [in_tts[i] & in_tts[j] for i, j in pairs]
    sp = GF2Span()
    for idx, tt in enumerate(mono_tts):
        ok = sp.insert(tt, 1 << idx)
        assert ok, f"Monomial {idx} linearly dependent (inputs not algebraically independent!)"
    quad_rows = []
    offset = 1 + n_vars
    for ot in out_tts:
        rem, comb = sp.reduce(ot)
        assert rem == 0, "Output is NOT a pure quadratic function of the input basis!"
        quad_rows.append([(comb >> (offset + p)) & 1 for p in range(len(pairs))])
    return quad_rows


def solve_quad_anf(name: str, n_vars: int, quad_rows: List[List[int]], m: int,
                   backend: str = "cadical", timeout_s: float = 20.0) -> dict:
    """
    Exact SAT synthesis of a depth-1 m-AND circuit matching `quad_rows` (d x C(n,2))
    across ALL 2^n inputs simultaneously!
    """
    t0 = time.perf_counter()
    pairs = [(i, j) for i in range(n_vars) for j in range(i + 1, n_vars)]
    P = len(pairs)
    d = len(quad_rows)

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

    def assert_lex_lt(A, B):
        eq_so_far = 0
        trigs = []
        for i in range(len(A) - 1, -1, -1):
            if eq_so_far == 0:
                add_cl([-A[i], B[i]])
            else:
                add_cl([-eq_so_far, -A[i], B[i]])
            trig = mk_and(-A[i], B[i])
            if eq_so_far != 0:
                trig = mk_and(eq_so_far, trig)
            trigs.append(trig)
            if i > 0:
                eq_i = -mk_xor2(A[i], B[i])
                eq_so_far = eq_i if eq_so_far == 0 else mk_and(eq_so_far, eq_i)
        add_cl(trigs)

    # Variables: a[k][0..n-1], b[k][0..n-1], c[j][0..m-1]
    a = [[new_v() for _ in range(n_vars)] for _ in range(m)]
    b = [[new_v() for _ in range(n_vars)] for _ in range(m)]
    c = [[new_v() for _ in range(m)] for _ in range(d)]

    # Symmetry breaking:
    # 1. Each gate has non-zero a[k], b[k] and a[k] < b[k]
    for k in range(m):
        add_cl(a[k])
        add_cl(b[k])
        assert_lex_lt(a[k], b[k])
    # 2. Gate ordering: (a[k], b[k]) < (a[k+1], b[k+1]) (breaks m! permutations!)
    for k in range(m - 1):
        assert_lex_lt(a[k] + b[k], a[k + 1] + b[k + 1])

    # Monomial matrix M[k][p] = (a[k][i] & b[k][j]) ^ (a[k][j] & b[k][i])
    M = [[0] * P for _ in range(m)]
    for k in range(m):
        for p, (i, j) in enumerate(pairs):
            t1 = mk_and(a[k][i], b[k][j])
            t2 = mk_and(a[k][j], b[k][i])
            M[k][p] = mk_xor2(t1, t2)

    # Output ANF constraints: for every output j and every monomial p:
    #   XOR_{k=0..m-1} (c[j][k] & M[k][p]) == quad_rows[j][p]
    for j in range(d):
        for p in range(P):
            terms = [mk_and(c[j][k], M[k][p]) for k in range(m)]
            add_xor(terms, quad_rows[j][p] == 1)

    # Solve with timeout
    deadline = t0 + timeout_s
    sat = None
    cms_sol = None
    try:
        while time.perf_counter() < deadline:
            if use_cms:
                sat, cms_sol = solver.solve(time_limit=max(0.05, deadline - time.perf_counter()), confl_limit=50000)
            else:
                solver.conf_budget(50000)
                sat = solver.solve_limited(expect_interrupt=True)
            if sat is not None:
                break
    finally:
        if not use_cms:
            solver.delete()

    status = "SAT" if sat is True else ("UNSAT" if sat is False else "TIMEOUT")
    gates_out = None
    if sat is True:
        mod = {i for i in range(1, len(cms_sol)) if cms_sol[i]} if use_cms else {l for l in solver.get_model() if l > 0}
        gates_out = []
        for k in range(m):
            la = [i for i in range(n_vars) if a[k][i] in mod]
            rb = [i for i in range(n_vars) if b[k][i] in mod]
            gates_out.append((la, rb))
    return {
        "name": name, "n": n_vars, "d": d, "P": P, "m": m, "backend": backend,
        "status": status, "nv": nv, "nc": nc, "elapsed": time.perf_counter() - t0,
        "gates": gates_out,
    }


def main():
    # 1) Build exact ANF matrices for power maps x^17 (4 independent outputs!), x^5, x^3
    X_TT = [sum(((x >> b) & 1) << x for x in range(256)) for b in range(8)]
    def pow_quad_rows(e: int):
        lut = [gf_pow(x, e) for x in range(256)]
        tts = [sum(((lut[x] >> b) & 1) << x for x in range(256)) for b in range(8)]
        # Keep linearly independent outputs modulo [1, X]
        sp = GF2Span()
        sp.insert(ONE_TT, 0)
        for xt in X_TT:
            sp.insert(xt, 0)
        indep = []
        for tt in tts:
            if sp.insert(tt, 0):
                indep.append(tt)
        return extract_quad_anf_from_tt(8, X_TT, indep)

    q_x17 = pow_quad_rows(17)
    q_x5  = pow_quad_rows(5)
    q_x3  = pow_quad_rows(3)

    # 2) Build exact ANF matrix for bp33d4 joint output-nibble pair0: W=[15,16,17,24,25,26] (n=6, d=4!)
    orig_w = eval_circuit(BP33D4_GATES)
    orig_o = solve_outputs(BP33D4_GATES)
    W = [15, 16, 17, 24, 25, 26]
    # Compressed inputs to W (non-const)
    in_sp = GF2Span()
    in_sp.insert(ONE_TT, 0)
    in_tts = []
    for g in W:
        for msk in BP33D4_GATES[g]:
            tt = eval_mask_tt(msk, orig_w)
            if in_sp.insert(tt, 0):
                in_tts.append(tt)
    w_mask = sum(1 << (9 + g) for g in W)
    out_sp = GF2Span()
    out_sp.insert(ONE_TT, 0)
    for tt in in_tts:
        out_sp.insert(tt, 0)
    out_tts = []
    for om in orig_o:
        proj = om & w_mask
        if proj:
            tt = eval_mask_tt(proj, orig_w)
            if out_sp.insert(tt, 0):
                out_tts.append(tt)
    q_pair0 = extract_quad_anf_from_tt(len(in_tts), in_tts, out_tts)

    jobs = [
        ("d4_pair0_6to6_cms",  len(in_tts), q_pair0, 6, "cms",     20.0),
        ("d4_pair0_6to5_cad",  len(in_tts), q_pair0, 5, "cadical", 25.0),
        ("d4_pair0_6to5_cms",  len(in_tts), q_pair0, 5, "cms",     25.0),
        ("x17_m9_cms",         8,           q_x17,   9, "cms",     25.0),
        ("x17_m8_cad",         8,           q_x17,   8, "cadical", 25.0),
        ("x5_m10_cad",         8,           q_x5,   10, "cadical", 25.0),
        ("x5_m11_cms",         8,           q_x5,   11, "cms",     25.0),
        ("x5_m12_cms",         8,           q_x5,   12, "cms",     25.0),
        ("x3_m11_cms",         8,           q_x3,   11, "cms",     25.0),
    ]
    print(f"=== Exact Quadratic ANF Monomial Synthesis ({len(jobs)} jobs) ===", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=9) as ex:
        futs = [ex.submit(solve_quad_anf, *j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            print(
                f"  [{r['status']:7s}] {r['name']:20s} | n={r['n']} d={r['d']} P={r['P']:2d} m={r['m']:2d} "
                f"({r['backend']:7s}) | {r['nv']:5d}v/{r['nc']:6d}c | {r['elapsed']:6.2f}s",
                flush=True,
            )


if __name__ == "__main__":
    main()
