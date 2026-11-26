#!/usr/bin/env python3
"""
attack_frontier.py — True Open-Frontier Attack Engine targeting NIST's Sept. 2026 Records:
  1. MC <= 27 (depth 5):  Compress NIST a28-ad5 Layer 1 (10 -> 9, Q_L1=7)
  2. MC <= 27 (depth 4):  Compress NIST a28-ad4 Layer 1 (9  -> 8, Q_L1=6)
  3. MC <= 34 (depth 3):  Compress NIST a35-ad3 Layer 1 (11 -> 10, Q_L1=8)

Uses Exact 28-Monomial Quadratic ANF + Exact GF(2) Quotient Reduction (Partial-Freeze LNS)
with parallel CaDiCaL 1.9.5 & native-XOR CryptoMiniSat workers.
"""

import base64
import concurrent.futures
import itertools
import os
import random
import subprocess
import time
from typing import Dict, List, Tuple

import pycryptosat
from pysat.solvers import Cadical195

ONE = (1 << 256) - 1
PAIRS8 = [(i, j) for i in range(8) for j in range(i + 1, 8)]  # 28 quadratic monomials on 8 vars


def gh_fetch_nist_circ(fname: str) -> str:
    os.makedirs("search/nist_cache", exist_ok=True)
    local = os.path.join("search/nist_cache", fname)
    if os.path.exists(local):
        return open(local, encoding="utf-8").read()
    out = subprocess.check_output(
        ["gh", "api", f"repos/usnistgov/Circuits/contents/data/slp/aes/aes-sbox/{fname}", "--jq", ".content"],
        text=True,
    ).strip()
    txt = base64.b64decode(out).decode("utf-8")
    with open(local, "w", encoding="utf-8") as f:
        f.write(txt)
    return txt


def gate_mono8(l_mask: int, r_mask: int) -> int:
    """28-bit quadratic ANF vector over x0..x7 (bits 1..8 of mask -> shift >> 1)."""
    lm = l_mask >> 1
    rm = r_mask >> 1
    v = 0
    for idx, (i, j) in enumerate(PAIRS8):
        c = (((lm >> i) & 1) & ((rm >> j) & 1)) ^ (((lm >> j) & 1) & ((rm >> i) & 1))
        if c:
            v |= (1 << idx)
    return v


def parse_nist_layer1(fname: str):
    txt = gh_fetch_nist_circ(fname)
    in_slp = False
    depth = {f"U{i}": 0 for i in range(8)}
    mask = {f"U{i}": (1 << (1 + i)) for i in range(8)}
    ands = []
    for raw in txt.splitlines():
        s = raw.strip()
        if s == "begin SLP":
            in_slp = True
            continue
        if s == "end SLP":
            break
        if not in_slp or not s or s.startswith("%") or s.startswith("#"):
            continue
        toks = s.split()
        op, o = toks[0], toks[1]
        if op == "AND":
            a, b = toks[2], toks[3]
            d = max(depth[a], depth[b]) + 1
            depth[o] = d
            idx = len(ands)
            mask[o] = 1 << (9 + idx)
            ands.append((o, idx, d, mask[a], mask[b]))
        elif op == "XOR":
            a, b = toks[2], toks[3]
            depth[o] = max(depth[a], depth[b])
            mask[o] = mask[a] ^ mask[b]
        elif op == "XNOR":
            a, b = toks[2], toks[3]
            depth[o] = max(depth[a], depth[b])
            mask[o] = mask[a] ^ mask[b] ^ 1
        elif op == "NOT":
            a = toks[2]
            depth[o] = depth[a]
            mask[o] = mask[a] ^ 1

    l1_gates = [(lm, rm) for _, _, d, lm, rm in ands if d == 1]
    l1_idxs = [idx for _, idx, d, _, _ in ands if d == 1]
    l1_monos = [gate_mono8(lm, rm) for lm, rm in l1_gates]
    l1_bit_to_pos = {9 + idx: pos for pos, idx in enumerate(l1_idxs)}
    l1_mask = sum(1 << (9 + idx) for idx in l1_idxs)

    # Extract exact downstream required quadratic monomial targets Q_L1 (in 28-bit space!)
    def proj_to_mono28(m: int) -> int:
        proj = m & l1_mask
        v = 0
        while proj:
            lsb = proj & -proj
            bit = lsb.bit_length() - 1
            v ^= l1_monos[l1_bit_to_pos[bit]]
            proj ^= lsb
        return v

    pivs = {}
    q_targets = []
    def add_req(m: int):
        v = proj_to_mono28(m)
        chk = v
        while chk:
            hb = chk.bit_length() - 1
            if hb in pivs:
                chk ^= pivs[hb]
            else:
                pivs[hb] = chk
                q_targets.append(v)
                break

    for _, _, d, lm, rm in ands:
        if d >= 2:
            add_req(lm)
            add_req(rm)
    for i in range(8):
        add_req(mask[f"S{i}"])

    return l1_gates, l1_monos, q_targets


def solve_l1_quotient(name: str, l1_monos: List[int], q_targets: List[int],
                      frozen_idx: List[int], target_new_m: int,
                      backend: str = "cadical", timeout_s: float = 25.0) -> dict:
    """
    Exact 28-monomial GF(2) Quotient-ANF synthesis:
    Freeze `frozen_idx` gates of Layer 1, and synthesize `target_new_m` new depth-1 AND gates
    spanning all remaining directions of `q_targets` modulo span(frozen)!
    """
    t0 = time.perf_counter()
    # RREF of frozen Layer-1 monomials in GF(2)^28
    pivs = {}
    for idx in frozen_idx:
        v = l1_monos[idx]
        for hb in sorted(pivs.keys(), reverse=True):
            if (v >> hb) & 1:
                v ^= pivs[hb]
        if v:
            hb = v.bit_length() - 1
            for b in list(pivs.keys()):
                if (pivs[b] >> hb) & 1:
                    pivs[b] ^= v
            pivs[hb] = v

    piv_bits = set(pivs.keys())
    q_coords = [c for c in range(28) if c not in piv_bits]
    q_support = []
    for c in q_coords:
        sup = [c]
        for hb, pv in pivs.items():
            if (pv >> c) & 1:
                sup.append(hb)
        q_support.append(sup)

    def proj(v: int) -> List[int]:
        out = []
        for sup in q_support:
            bit = 0
            for p in sup:
                bit ^= (v >> p) & 1
            out.append(bit)
        return out

    # Reduce q_targets modulo frozen span
    rem_pivs = {}
    q_rem = []
    for t in q_targets:
        v = t
        for hb in sorted(pivs.keys(), reverse=True):
            if (v >> hb) & 1:
                v ^= pivs[hb]
        chk = v
        for hb in sorted(rem_pivs.keys(), reverse=True):
            if (chk >> hb) & 1:
                chk ^= rem_pivs[hb]
        if chk:
            rem_pivs[chk.bit_length() - 1] = chk
            q_rem.append(proj(v))

    d_rem = len(q_rem)
    Q_dim = len(q_coords)
    m = target_new_m
    if d_rem > m:
        return {
            "name": name, "w": len(l1_monos) - len(frozen_idx), "m": m,
            "d_rem": d_rem, "Q_dim": Q_dim, "backend": backend,
            "status": "RANK_UNSAT", "nv": 0, "nc": 0, "elapsed": 0.0, "new_gates": None,
        }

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
                pos.append(-lit); rv = not rv
            else:
                pos.append(lit)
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

    a = [[new_v() for _ in range(8)] for _ in range(m)]
    b = [[new_v() for _ in range(8)] for _ in range(m)]
    c = [[new_v() for _ in range(m)] for _ in range(d_rem)]
    for k in range(m):
        add_cl(a[k]); add_cl(b[k]); assert_lex_lt(a[k], b[k])
    for k in range(m - 1):
        assert_lex_lt(a[k] + b[k], a[k + 1] + b[k + 1])

    M_q = [[0] * Q_dim for _ in range(m)]
    for k in range(m):
        M_raw = [mk_xor2(mk_and(a[k][i], b[k][j]), mk_and(a[k][j], b[k][i])) for (i, j) in PAIRS8]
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
        for k in range(m):
            lm = sum(1 << (1 + i) for i in range(8) if a[k][i] in mod)
            rm = sum(1 << (1 + i) for i in range(8) if b[k][i] in mod)
            new_gates.append((lm, rm))
    return {
        "name": name, "w": len(l1_monos) - len(frozen_idx), "m": m,
        "d_rem": d_rem, "Q_dim": Q_dim, "backend": backend,
        "status": status, "nv": nv, "nc": nc, "elapsed": time.perf_counter() - t0,
        "new_gates": new_gates,
    }


def main():
    targets = [
        ("a28_ad5_L1", "aes-sbox-a28-ad5-g128-gd20-xx100-27.circ.txt"),  # 10 -> 9 => 27 ANDs!
        ("a28_ad4_L1", "aes-sbox-a28-ad4-g134-gd20-xx106-41.circ.txt"),  # 9  -> 8 => 27 ANDs @ depth 4!
        ("a35_ad3_L1", "aes-sbox-a35-ad3-g139-gd27-xx104-38.circ.txt"),  # 11 -> 10 => 34 ANDs @ depth 3!
    ]
    jobs = []
    rng = random.Random(2026)

    for tag, fname in targets:
        l1_gates, l1_monos, q_targets = parse_nist_layer1(fname)
        nL1 = len(l1_monos)
        print(f"Loaded {tag}: nL1={nL1}, |Q_L1|={len(q_targets)}")

        # Find all rank-valid subsets to unfreeze of sizes w = 5, 6, 7 (plus full nL1 -> nL1-1)
        def d_rem_of(fr):
            pivs = {}
            for idx in fr:
                v = l1_monos[idx]
                while v:
                    hb = v.bit_length()-1
                    if hb in pivs: v ^= pivs[hb]
                    else: pivs[hb] = v; break
            rp = {}
            for t in q_targets:
                v = t
                for hb in sorted(pivs.keys(), reverse=True):
                    if (v >> hb) & 1: v ^= pivs[hb]
                for hb in sorted(rp.keys(), reverse=True):
                    if (v >> hb) & 1: v ^= rp[hb]
                if v: rp[v.bit_length()-1] = v
            return len(rp)

        for w in [5, 6, 7]:
            if w > nL1: continue
            valid_subs = []
            for unfr in itertools.combinations(range(nL1), w):
                fr = [i for i in range(nL1) if i not in unfr]
                dr = d_rem_of(fr)
                if dr <= w - 1:
                    valid_subs.append((dr, fr))
            valid_subs.sort(key=lambda t: t[0])
            # Pick lowest-d_rem subsets (easiest to compress!)
            for si, (dr, fr) in enumerate(valid_subs[:2]):
                jobs.append((f"{tag}_w{w}to{w-1}_{si}_cad", l1_monos, q_targets, fr, w - 1, "cadical", 20.0))
                if w >= 6 and si == 0:
                    jobs.append((f"{tag}_w{w}to{w-1}_{si}_cms", l1_monos, q_targets, fr, w - 1, "cms", 20.0))

    print(f"\n=== Running {len(jobs)} True-Frontier Layer-1 Quotient-ANF Jobs (27 ANDs / 34@d3!) ===", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=12) as ex:
        futs = [ex.submit(solve_l1_quotient, *j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            print(
                f"  [{r['status']:10s}] {r['name']:24s} | {r['w']:2d}->{r['m']} "
                f"(d_rem={r['d_rem']}, Q={r['Q_dim']:2d}, {r['backend']:7s}) | "
                f"{r['nv']:4d}v/{r['nc']:5d}c | {r['elapsed']:6.2f}s",
                flush=True,
            )
            if r["status"] == "SAT":
                print(f"  >>> TRUE WORLD-RECORD BREAKTHROUGH FOUND ON {r['name']}!! <<<")
                print(f"      new_gates = {r['new_gates']}")


if __name__ == "__main__":
    main()
