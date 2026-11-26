#!/usr/bin/env python3
"""
power_synth.py — Strategy #3a: Exact Multiplicative Complexity Synthesis of GF(2^8) Power Maps
for Non-Tower Decompositions (especially the unique deg-3 + deg-3 depth-4 factorization
x^254 ~ x^13 o x^19, and intermediate quadratic maps x^5, x^3, x^9).

Uses Compressed Incremental CEGAR with native-XOR CryptoMiniSat (or CaDiCaL)
plus exact GF(2) span verification over all 256 inputs.
"""

import argparse
import concurrent.futures
import time
from typing import List, Tuple

import pycryptosat
from pysat.solvers import Cadical195

from cegar_lns import ONE_TT, X_TT, GF2Span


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


def power_map_tts(e: int) -> List[int]:
    lut = [gf_pow(x, e) for x in range(256)]
    return [sum(((lut[x] >> b) & 1) << x for x in range(256)) for b in range(8)]


def synth_power_map(exp: int, layers: List[int], backend: str = "cms",
                    timeout_s: float = 30.0, init_pats: int = 24, ce_batch: int = 4) -> dict:
    """
    Search for an exact XAG circuit over {x0..x7} computing x -> x^exp in GF(2^8)
    with m = len(layers) AND gates at exact depth layers `layers` (e.g. [1]*12 for depth-1,
    or [1]*k1 + [2]*k2 for depth-2).
    Note: x^exp has constant term 0 and only even/odd degree terms; since 0 -> 0 and
    quadratic/cubic maps have no constant term needed for homogeneous x^e, we still
    keep wire 0 = const 1 optional or omitted (for homogeneous x^e over GF(2^8),
    notice every monomial in x^e has degree <= w_2(e), and const 1 is never needed
    for pure depth-1 quadratic maps x^3, x^5, x^9, x^17!).
    """
    t0 = time.perf_counter()
    targets = power_map_tts(exp)
    m = len(layers)
    use_const = (max(layers) >= 2)
    B_tts = ([ONE_TT] + list(X_TT)) if use_const else list(X_TT)
    r = len(B_tts)
    first_nc = 1 if use_const else 0

    all_pats = []
    for x in range(256):
        ib = tuple((tt >> x) & 1 for tt in B_tts)
        ob = tuple((tt >> x) & 1 for tt in targets)
        all_pats.append((x, ib, ob))

    use_cms = (backend == "cms")
    solver = pycryptosat.Solver() if use_cms else Cadical195()
    nv = 0
    nc = 0

    def new_v() -> int:
        nonlocal nv
        nv += 1
        return nv

    def add_cl(cl: List[int]):
        nonlocal nc
        solver.add_clause(cl)
        nc += 1

    def add_xor(lits: List[int], rhs: bool):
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
        solver.add_xor_clause(pos, rv)
        nc += 1

    def mk_and(x: int, y: int) -> int:
        z = new_v()
        add_cl([-z, x])
        add_cl([-z, y])
        add_cl([z, -x, -y])
        return z

    def mk_xor2(x: int, y: int) -> int:
        z = new_v()
        if use_cms:
            add_xor([z, x, y], False)
        else:
            add_cl([-z, -x, -y])
            add_cl([-z, x, y])
            add_cl([z, -x, y])
            add_cl([z, x, -y])
        return z

    def mk_xor_tree(lits: List[int]) -> int:
        if not lits:
            return 0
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

    def assert_xor_eq(lits: List[int], target: bool):
        if use_cms:
            add_xor(lits, target)
            return
        if not lits:
            if target:
                add_cl([])
            return
        if len(lits) == 1:
            add_cl([lits[0] if target else -lits[0]])
            return
        cur = list(lits)
        while len(cur) > 2:
            nxt = [mk_xor2(cur[i], cur[i + 1]) for i in range(0, len(cur) - 1, 2)]
            if len(cur) & 1:
                nxt.append(cur[-1])
            cur = nxt
        a0, b0 = cur[0], cur[1]
        if target:
            add_cl([a0, b0])
            add_cl([-a0, -b0])
        else:
            add_cl([-a0, b0])
            add_cl([a0, -b0])

    def assert_lex_lt(A: List[int], B: List[int]):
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

    # Gate selector vars respecting depth layers
    a_var = [[new_v() for _ in range(r + k)] for k in range(m)]
    b_var = [[new_v() for _ in range(r + k)] for k in range(m)]
    c_var = [[new_v() for _ in range(r + m)] for _ in range(8)]

    allowed = [[True] * (r + k) for k in range(m)]
    for k in range(m):
        lk = layers[k]
        for mp in range(k):
            if layers[mp] >= lk:
                allowed[k][r + mp] = False
                add_cl([-a_var[k][r + mp]])
                add_cl([-b_var[k][r + mp]])
        nz_a = [a_var[k][i] for i in range(first_nc, r + k) if allowed[k][i]]
        nz_b = [b_var[k][i] for i in range(first_nc, r + k) if allowed[k][i]]
        add_cl(nz_a)
        add_cl(nz_b)
        assert_lex_lt(nz_a, nz_b)

    # Same-layer permutation symmetry breaking
    for k in range(m - 1):
        if layers[k] == layers[k + 1]:
            vk = ([a_var[k][i] for i in range(r + k) if allowed[k][i]] +
                  [b_var[k][i] for i in range(r + k) if allowed[k][i]])
            vk1 = ([a_var[k + 1][i] for i in range(r + k) if allowed[k][i]] +
                   [b_var[k + 1][i] for i in range(r + k) if allowed[k][i]])
            assert_lex_lt(vk, vk1)

    def add_pat(x: int):
        _, ib, ob = all_pats[x]
        u_val = [0] * m
        for k in range(m):
            lt = [a_var[k][i] for i in range(r) if allowed[k][i] and ib[i]]
            rt = [b_var[k][i] for i in range(r) if allowed[k][i] and ib[i]]
            for mp in range(k):
                if allowed[k][r + mp]:
                    lt.append(mk_and(a_var[k][r + mp], u_val[mp]))
                    rt.append(mk_and(b_var[k][r + mp], u_val[mp]))
            ll = mk_xor_tree(lt)
            rl = mk_xor_tree(rt)
            if ll == 0 or rl == 0:
                z = new_v()
                add_cl([-z])
                u_val[k] = z
            else:
                u_val[k] = mk_and(ll, rl)
        for j in range(8):
            ot = [c_var[j][i] for i in range(r) if ib[i]]
            for k in range(m):
                ot.append(mk_and(c_var[j][r + k], u_val[k]))
            assert_xor_eq(ot, ob[j] == 1)

    # Seed with diverse nonzero inputs (skip x=0 since 0->0 is trivial for homogeneous maps)
    # Include all 8 weight-1 inputs + weight-2 pairs + pseudorandom spread
    seed_xs = [1 << i for i in range(8)]
    for i in range(8):
        seed_xs.append((1 << i) | (1 << ((i + 1) % 8)))
    for x in range(3, 256, 11):
        if x not in seed_xs:
            seed_xs.append(x)
    used = set()
    for x in seed_xs[:init_pats]:
        used.add(x)
        add_pat(x)

    deadline = t0 + timeout_s
    iters = 0
    status = "TIMEOUT"
    found_gates = None
    try:
        while True:
            if time.perf_counter() >= deadline:
                break
            iters += 1
            sat = None
            cms_sol = None
            while time.perf_counter() < deadline:
                if use_cms:
                    sat, cms_sol = solver.solve(time_limit=max(0.05, deadline - time.perf_counter()), confl_limit=25000)
                else:
                    solver.conf_budget(25000)
                    sat = solver.solve_limited(expect_interrupt=True)
                if sat is not None:
                    break
            if sat is None:
                status = "TIMEOUT"
                break
            if sat is False:
                status = "UNSAT"
                break

            mod = {i for i in range(1, len(cms_sol)) if cms_sol[i]} if use_cms else {l for l in solver.get_model() if l > 0}
            cand_tts = list(B_tts)
            cand_gates = []
            for k in range(m):
                lbits = [i for i in range(r + k) if a_var[k][i] in mod]
                rbits = [i for i in range(r + k) if b_var[k][i] in mod]
                cand_gates.append((lbits, rbits))
                lv = 0
                for i in lbits:
                    lv ^= cand_tts[i]
                rv = 0
                for i in rbits:
                    rv ^= cand_tts[i]
                cand_tts.append(lv & rv)

            sp = GF2Span()
            for i, tt in enumerate(cand_tts):
                sp.insert(tt, 1 << i)
            if sp.solve_all(targets) is not None:
                status = "SAT"
                found_gates = cand_gates
                break

            # Find worst counterexamples
            cand_out = []
            for j in range(8):
                ov = 0
                for i in range(r + m):
                    if c_var[j][i] in mod:
                        ov ^= cand_tts[i]
                cand_out.append(ov)
            ces = []
            for x in range(1, 256):
                if x in used:
                    continue
                errs = sum(1 for j in range(8) if ((cand_out[j] >> x) & 1) != ((targets[j] >> x) & 1))
                if errs:
                    ces.append((errs, x))
            ces.sort(reverse=True)
            for _, x in ces[:ce_batch]:
                used.add(x)
                add_pat(x)
    finally:
        if not use_cms:
            solver.delete()

    return {
        "exp": exp,
        "m": m,
        "layers": layers,
        "backend": backend,
        "status": status,
        "pats": len(used),
        "iters": iters,
        "nv": nv,
        "nc": nc,
        "elapsed": time.perf_counter() - t0,
        "gates": found_gates,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()

    # Probe exact quadratic MC of x^5 (and x^17 sanity check = 9 ANDs!)
    # plus depth-2 cubic targets x^13 and x^19 (if MC(x^13)+MC(x^19) <= 32 -> depth-4 record!)
    specs = [
        (17, [1]*9, "cms"),           # Known SAT: x^17 in 9 ANDs (sanity check!)
        (17, [1]*8, "cadical"),       # Test if x^17 < 9 ANDs (expected UNSAT)
        (5,  [1]*12, "cms"),          # Probe MC(x^5) <= 12
        (5,  [1]*14, "cms"),          # Probe MC(x^5) <= 14
        (5,  [1]*16, "cms"),          # Probe MC(x^5) <= 16
        (13, [1]*7 + [2]*8, "cms"),   # Probe MC(x^13) <= 15 at depth 2!
        (13, [1]*8 + [2]*8, "cms"),   # Probe MC(x^13) <= 16 at depth 2!
        (19, [1]*7 + [2]*8, "cms"),   # Probe MC(x^19) <= 15 at depth 2!
        (19, [1]*8 + [2]*8, "cms"),   # Probe MC(x^19) <= 16 at depth 2!
        (7,  [1]*4 + [2]*8, "cms"),   # Probe MC(x^7)  <= 12 at depth 2 (for 3-stage x^7 o x^7 o x^13)!
    ]
    print(f"=== Strategy #3a Power-Map Synthesis ({len(specs)} probes, timeout={args.timeout}s) ===", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(synth_power_map, e, ly, bk, args.timeout) for e, ly, bk in specs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            l_desc = f"d{max(r['layers'])}({r['layers'].count(1)}+{r['layers'].count(2)})"
            print(
                f"  [{r['status']:7s}] x^{r['exp']:<2d} m={r['m']:2d} {l_desc:9s} ({r['backend']:7s}) | "
                f"pats={r['pats']:3d}/256 it={r['iters']:2d} | {r['nv']:5d}v/{r['nc']:6d}c | {r['elapsed']:6.2f}s",
                flush=True,
            )


if __name__ == "__main__":
    main()
