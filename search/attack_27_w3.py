#!/usr/bin/env python3
"""Laser-targeted 27-AND World-Record Attack using the EXACT 3 rank-2 forms
g0_1, g0_2, g0_3 in Q(Delta) ∩ Q(X, D)!
1. Verify each g0_i is realizable as Gate 0 of a 5-AND GF(2^4) inverter.
2. Run rank-valid Quotient-ANF SAT bridge jobs (w=2, 3, 4) replacing a12 with g0_i!
   If ANY returns SAT -> 9 (L1) + 5 (Delta^-1) + 13 (L4) = 27 AND GATES!!
"""
import concurrent.futures, itertools, os, sys, time
sys.path.insert(0, os.path.dirname(__file__))
from attack_27_bridge import (
    extract_a28_ad4_anf_model, gf2_rank, solve_bridge_27, ONE
)
from hunt_27_g0 import build_basis, reduce_v, in_span

def main():
    X_tts, l1_tts, delta_4, D_tts, mid_tts, last, s_tts = extract_a28_ad4_anf_model()
    V12 = X_tts + D_tts
    last_tts = [a[7] for a in last]
    monos = [ONE] + V12 + [V12[i] & V12[j] for i in range(12) for j in range(i + 1, 12)]
    B_mono = build_basis(monos)
    B_1del = build_basis([ONE] + delta_4)

    # Extract the exact 3 rank-2 forms g0 in Q(Delta) ∩ Q(X, D)!
    seen = set()
    g0_list = []
    for m1 in range(1, 16):
        v1 = 0
        for i in range(4):
            if (m1 >> i) & 1: v1 ^= delta_4[i]
        for m2 in range(m1 + 1, 16):
            v2 = 0
            for i in range(4):
                if (m2 >> i) & 1: v2 ^= delta_4[i]
            prod = v1 & v2
            red = reduce_v(B_1del, prod)
            if red not in seen:
                seen.add(red)
                if in_span(B_mono, prod):
                    g0_list.append((m1, m2, prod))
    print(f"[W3] Found {len(g0_list)} exact rank-2 forms in Q(Delta) ∩ Q(X,D): {[(hex(a), hex(b)) for a,b,_ in g0_list]}")

    # Check which subsets of size w=2, 3, 4 have rank_valid d_rem <= w for each g0!
    jobs = []
    for gi, (m1, m2, g0) in enumerate(g0_list):
        base_free = l1_tts + [g0]
        # Check d_rem for w=1, 2, 3, 4
        for w in (2, 3, 4):
            valid_subs = []
            for sub in itertools.combinations(range(13), w):
                fr = [last_tts[i] for i in range(13) if i not in sub]
                span_f = [ONE] + V12 + base_free + fr
                d_rem = gf2_rank(span_f + s_tts) - gf2_rank(span_f)
                if d_rem <= w:
                    valid_subs.append((d_rem, sub))
            print(f"  g0[{gi}] (m1={m1:04b}, m2={m2:04b}) w={w}: {len(valid_subs)} rank-valid subsets (min d_rem={min((x[0] for x in valid_subs), default=-1)})")
            # Schedule up to 8 subsets per (gi, w) with smallest d_rem!
            valid_subs.sort()
            cap = 8 if w <= 3 else 4
            timeout = 12.0 if w == 2 else (25.0 if w == 3 else 45.0)
            for si, (dr, sub) in enumerate(valid_subs[:cap]):
                fr = [last_tts[i] for i in range(13) if i not in sub]
                jobs.append((f"27_g0{gi}_w{w}_{si}", V12, base_free, fr, s_tts, w, "cadical", timeout))

    print(f"\n=== Launching {len(jobs)} Exact W3 27-AND Bridge Jobs ===", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=12) as ex:
        futs = [ex.submit(solve_bridge_27, *j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            print(
                f"  [{r['status']:11s}] {r['name']:18s} | w={r['w']} (d_rem={r['d_rem']:2d}, Q={r['Q_dim']:2d}) | "
                f"{r['nv']:4d}v/{r['nc']:5d}c | {r['elapsed']:6.2f}s",
                flush=True,
            )
            if r["status"] == "SAT":
                print(f"\n  >>> HOLY GRAIL 27-AND WORLD RECORD HIT ON {r['name']}!! <<<")
                print(f"      new_gates = {r['new_gates']}\n", flush=True)

if __name__ == "__main__":
    main()
