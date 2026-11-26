#!/usr/bin/env python3
"""
hunt_records.py — Laser-Targeted Rank-Valid Exact Quotient-ANF Record Hunter!

Targets TWO true open world-record frontiers (vs NIST usnistgov/Circuits Sept. 2026):
  1. <= 34 ANDs @ AND-depth 3 (beating NIST's 35-AND depth-3 record!):
     Compresses a35-ad3 Layer 3 (12 -> 11 ANDs, |V_L3|=10 -> only 45 monomials!)
     on ALL 4 rank-valid w=3->2 subsets + top rank-valid w=4->3 subsets!
  2. <= 27 ANDs @ AND-depth 4 and depth 5 (beating NIST's 28-AND record!):
     - ALL 6 rank-valid w=4->3 subsets of a28-ad4 Layer 4 (13 -> 12 => 27 ANDs @ depth 4!)
     - Top d_rem=3 (extra headroom!) w=4->4 subsets of a28-ad4 without a12 (=> 27 ANDs @ depth 5!)
"""

import concurrent.futures
import itertools
import time
from typing import List, Tuple

import pycryptosat
from pysat.solvers import Cadical195

from attack_27_bridge import (
    ONE,
    parse_ncff,
    gf2_rank,
    build_gf2_span,
    reduce_span,
    extract_a28_ad4_anf_model,
)


def solve_quotient_general(name: str, V_in: List[int], base_free_tts: List[int],
                           frozen_tts: List[int], targets_tts: List[int], target_m: int,
                           backend: str = "cadical", timeout_s: float = 25.0) -> dict:
    """Exact GF(2)^256 Quotient-ANF synthesis over arbitrary `n = len(V_in)` input variables."""
    t0 = time.perf_counter()
    n = len(V_in)
    PAIRS = [(i, j) for i in range(n) for j in range(i + 1, n)]
    P = len(PAIRS)

    # 1. RREF of F_span in GF(2)^256
    f_pivs = {}
    for v in [ONE] + list(V_in) + list(base_free_tts) + list(frozen_tts):
        for hb in sorted(f_pivs.keys(), reverse=True):
            if (v >> hb) & 1:
                v ^= f_pivs[hb]
        if v:
            hb = v.bit_length() - 1
            for b in list(f_pivs.keys()):
                if (f_pivs[b] >> hb) & 1:
                    f_pivs[b] ^= v
            f_pivs[hb] = v

    def red_f(v: int) -> int:
        for hb in sorted(f_pivs.keys(), reverse=True):
            if (v >> hb) & 1:
                v ^= f_pivs[hb]
        return v

    pair_red = [red_f(V_in[i] & V_in[j]) for i, j in PAIRS]
    t_red = [red_f(s) for s in targets_tts]

    # 2. Quotient RREF over span(pair_red)
    rref_q = {}
    for v in pair_red:
        for hb in sorted(rref_q.keys(), reverse=True):
            if (v >> hb) & 1:
                v ^= rref_q[hb]
        if v:
            hb = v.bit_length() - 1
            for b in list(rref_q.keys()):
                if (rref_q[b] >> hb) & 1:
                    rref_q[b] ^= v
            rref_q[hb] = v
    q_hbs = sorted(rref_q.keys(), reverse=True)
    Q_dim = len(q_hbs)

    def coords_in_q(v: int):
        r = v
        bits = []
        for hb in q_hbs:
            bit = (r >> hb) & 1
            bits.append(bit)
            if bit:
                r ^= rref_q[hb]
        return (r == 0), bits

    pair_coords = []
    for pr in pair_red:
        ok, bits = coords_in_q(pr)
        assert ok
        pair_coords.append(bits)

    rem_pivs = {}
    q_rem = []
    for sr in t_red:
        ok, bits = coords_in_q(sr)
        if not ok:
            return {
                "name": name, "n": n, "m": target_m, "d_rem": -1, "Q_dim": Q_dim,
                "backend": backend, "status": "OUT_OF_SPAN", "nv": 0, "nc": 0,
                "elapsed": time.perf_counter() - t0, "new_gates": None,
            }
        chk = sr
        for hb in sorted(rem_pivs.keys(), reverse=True):
            if (chk >> hb) & 1:
                chk ^= rem_pivs[hb]
        if chk:
            rem_pivs[chk.bit_length() - 1] = chk
            q_rem.append(bits)

    d_rem = len(q_rem)
    m = target_m
    if d_rem > m:
        return {
            "name": name, "n": n, "m": m, "d_rem": d_rem, "Q_dim": Q_dim,
            "backend": backend, "status": "RANK_UNSAT", "nv": 0, "nc": 0,
            "elapsed": time.perf_counter() - t0, "new_gates": None,
        }

    q_support = [[p for p in range(P) if pair_coords[p][qi]] for qi in range(Q_dim)]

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
        pos = []; rv = rhs
        for lit in lits:
            if lit < 0: pos.append(-lit); rv = not rv
            else: pos.append(lit)
        if not pos:
            if rv: add_cl([])
            return
        if len(pos) == 1:
            add_cl([pos[0] if rv else -pos[0]])
            return
        if use_cms:
            solver.add_xor_clause(pos, rv); nc += 1
        else:
            cur = list(pos)
            while len(cur) > 2:
                nxt = []
                for i in range(0, len(cur) - 1, 2):
                    z = new_v(); x, y = cur[i], cur[i + 1]
                    add_cl([-z, -x, -y]); add_cl([-z, x, y]); add_cl([z, -x, y]); add_cl([z, x, -y])
                    nxt.append(z)
                if len(cur) & 1: nxt.append(cur[-1])
                cur = nxt
            a0, b0 = cur[0], cur[1]
            if rv: add_cl([a0, b0]); add_cl([-a0, -b0])
            else: add_cl([-a0, b0]); add_cl([a0, -b0])

    def mk_and(x, y):
        z = new_v(); add_cl([-z, x]); add_cl([-z, y]); add_cl([z, -x, -y]); return z

    def mk_xor2(x, y):
        z = new_v()
        if use_cms: add_xor([z, x, y], False)
        else: add_cl([-z, -x, -y]); add_cl([-z, x, y]); add_cl([z, -x, y]); add_cl([z, x, -y])
        return z

    def mk_xor_var(lits):
        if not lits:
            z = new_v(); add_cl([-z]); return z
        if len(lits) == 1: return lits[0]
        if use_cms:
            z = new_v(); add_xor([z] + lits, False); return z
        cur = list(lits)
        while len(cur) > 1:
            nxt = [mk_xor2(cur[i], cur[i + 1]) for i in range(0, len(cur) - 1, 2)]
            if len(cur) & 1: nxt.append(cur[-1])
            cur = nxt
        return cur[0]

    def assert_lex_lt(A, B):
        eq = 0; trigs = []
        for i in range(len(A) - 1, -1, -1):
            add_cl([-A[i], B[i]] if eq == 0 else [-eq, -A[i], B[i]])
            t = mk_and(-A[i], B[i])
            if eq: t = mk_and(eq, t)
            trigs.append(t)
            if i > 0:
                ei = -mk_xor2(A[i], B[i])
                eq = ei if eq == 0 else mk_and(eq, ei)
        add_cl(trigs)

    a = [[new_v() for _ in range(n)] for _ in range(m)]
    b = [[new_v() for _ in range(n)] for _ in range(m)]
    c = [[new_v() for _ in range(m)] for _ in range(d_rem)]
    for k in range(m):
        add_cl(a[k]); add_cl(b[k]); assert_lex_lt(a[k], b[k])
    for k in range(m - 1):
        assert_lex_lt(a[k] + b[k], a[k + 1] + b[k + 1])

    M_q = [[0] * Q_dim for _ in range(m)]
    for k in range(m):
        M_raw = [mk_xor2(mk_and(a[k][i], b[k][j]), mk_and(a[k][j], b[k][i])) for (i, j) in PAIRS]
        for qi, sup in enumerate(q_support):
            M_q[k][qi] = mk_xor_var([M_raw[p] for p in sup])

    for j in range(d_rem):
        for qi in range(Q_dim):
            add_xor([mk_and(c[j][k], M_q[k][qi]) for k in range(m)], q_rem[j][qi] == 1)

    deadline = t0 + timeout_s
    sat = None; cms_sol = None; cad_model = None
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
        new_tts = []
        for k in range(m):
            lm = sum(1 << i for i in range(n) if a[k][i] in mod)
            rm = sum(1 << i for i in range(n) if b[k][i] in mod)
            new_gates.append((lm, rm))
            vl = 0; vr = 0
            for i in range(n):
                if (lm >> i) & 1: vl ^= V_in[i]
                if (rm >> i) & 1: vr ^= V_in[i]
            new_tts.append(vl & vr)
        full = [ONE] + list(V_in) + list(base_free_tts) + list(frozen_tts) + new_tts
        assert gf2_rank(full + targets_tts) == gf2_rank(full)

    return {
        "name": name, "n": n, "m": m, "d_rem": d_rem, "Q_dim": Q_dim,
        "backend": backend, "status": status, "nv": nv, "nc": nc,
        "elapsed": time.perf_counter() - t0, "new_gates": new_gates,
    }


def main():
    jobs = []

    # =========================================================================
    # FRONTIER A: <= 34 ANDs @ AND-depth 3 (a35-ad3 Layer 3: 12 -> 11!)
    # =========================================================================
    ands3, s3, tt3 = parse_ncff("search/nist_cache/aes-sbox-a35-ad3-g139-gd27-xx104-38.circ.txt")
    l3 = [a for a in ands3 if a[2] == 3]
    l3_tts = [a[7] for a in l3]
    p3 = build_gf2_span([ONE])
    V_l3 = []
    for a in l3:
        for v in (a[5], a[6]):
            r, _ = reduce_span(p3, v)
            if r:
                p3[r.bit_length() - 1] = (r, 0)
                V_l3.append(v)
    base_prev3 = [tt3[f"U{i}"] for i in range(8)] + [a[7] for a in ands3 if a[2] in (1, 2)]

    # ALL 4 rank-valid w=3->2 subsets + top 6 rank-valid w=4->3 subsets!
    rv3_3to2 = []
    for unfr in itertools.combinations(range(12), 3):
        fr = [l3_tts[i] for i in range(12) if i not in unfr]
        dr = gf2_rank([ONE] + base_prev3 + fr + s3) - gf2_rank([ONE] + base_prev3 + fr)
        if dr <= 2:
            rv3_3to2.append((dr, unfr))
    for idx, (dr, unfr) in enumerate(rv3_3to2):
        fr = [l3_tts[i] for i in range(12) if i not in unfr]
        jobs.append((f"34d3_L3_3to2_{idx}", V_l3, base_prev3, fr, s3, 2, "cadical", 20.0))

    rv3_4to3 = []
    for unfr in itertools.combinations(range(12), 4):
        fr = [l3_tts[i] for i in range(12) if i not in unfr]
        dr = gf2_rank([ONE] + base_prev3 + fr + s3) - gf2_rank([ONE] + base_prev3 + fr)
        if dr <= 3:
            rv3_4to3.append((dr, unfr))
    for idx, (dr, unfr) in enumerate(rv3_4to3[:6]):
        fr = [l3_tts[i] for i in range(12) if i not in unfr]
        jobs.append((f"34d3_L3_4to3_{idx}", V_l3, base_prev3, fr, s3, 3, "cadical", 25.0))

    # =========================================================================
    # FRONTIER B: <= 27 ANDs @ AND-depth 4 & depth 5 (a28-ad4 Layer 4!)
    # =========================================================================
    X4, l1_4, delta_4, D4, mid4, last4, s4 = extract_a28_ad4_anf_model()
    V12 = X4 + D4
    last4_tts = [a[7] for a in last4]

    # ALL 6 rank-valid w=4->3 subsets for 27 ANDs @ depth 4 (keeping a12)!
    rv4_4to3 = []
    for unfr in itertools.combinations(range(13), 4):
        fr = [last4_tts[i] for i in range(13) if i not in unfr]
        dr = gf2_rank([ONE] + V12 + l1_4 + [mid4[2]] + fr + s4) - gf2_rank([ONE] + V12 + l1_4 + [mid4[2]] + fr)
        if dr <= 3:
            rv4_4to3.append((dr, unfr))
    for idx, (dr, unfr) in enumerate(rv4_4to3):
        fr = [last4_tts[i] for i in range(13) if i not in unfr]
        jobs.append((f"27d4_L4_4to3_{idx}", V12, l1_4 + [mid4[2]], fr, s4, 3, "cadical", 25.0))

    # Top 6 d_rem=3 w=4->4 subsets for 27 ANDs @ depth 5 (DROPPING a12! Extra gate of headroom!)
    rv4_noA12 = []
    for unfr in itertools.combinations(range(13), 4):
        fr = [last4_tts[i] for i in range(13) if i not in unfr]
        dr = gf2_rank([ONE] + V12 + l1_4 + fr + s4) - gf2_rank([ONE] + V12 + l1_4 + fr)
        if dr <= 3:
            rv4_noA12.append((dr, unfr))
    for idx, (dr, unfr) in enumerate(rv4_noA12[:6]):
        fr = [last4_tts[i] for i in range(13) if i not in unfr]
        jobs.append((f"27d5_noA12_4to4_{idx}", V12, l1_4, fr, s4, 4, "cadical", 30.0))

    print(f"\n=== Launching {len(jobs)} Rank-Valid Record-Hunter Jobs (34@d3 + 27@d4 + 27@d5!) ===", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=12) as ex:
        futs = [ex.submit(solve_quotient_general, *j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            print(
                f"  [{r['status']:11s}] {r['name']:20s} | n={r['n']:2d} m={r['m']} "
                f"(d_rem={r['d_rem']}, Q={r['Q_dim']:2d}, {r['backend']:7s}) | "
                f"{r['nv']:4d}v/{r['nc']:5d}c | {r['elapsed']:6.2f}s",
                flush=True,
            )
            if r["status"] == "SAT":
                print(f"  >>> REAL WORLD RECORD FOUND ON {r['name']}!! <<<")
                print(f"      new_gates = {r['new_gates']}")


if __name__ == "__main__":
    main()
