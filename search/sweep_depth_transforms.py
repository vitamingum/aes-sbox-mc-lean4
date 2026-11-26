#!/usr/bin/env python3
"""Sweep GF(2^8) automorphisms + S3/constant-flip local search for minimum tree_GD_LB and popcount."""
import os, random
from analyze_nist_bounds import (
    extract_skeleton, min_tree_gd, apply_automorphism, verify_skeleton
)

def apply_gate_transform(ands, outs, k, mode):
    """Apply one of 6 exact algebraic transforms to AND gate k:
    mode 0: (L, R) -> a_k  (identity)
    mode 1: (L^R^1, R) -> a_k  (no downstream shift!)
    mode 2: (L, L^R^1) -> a_k  (no downstream shift!)
    mode 3: (L^1, R) -> a_k ^ R  (shift downstream by R)
    mode 4: (L, R^1) -> a_k ^ L  (shift downstream by L)
    mode 5: (L^R, R) -> a_k ^ R  (shift downstream by R)
    mode 6: (L, L^R) -> a_k ^ L  (shift downstream by L)
    mode 7: (L^1, R^1) -> a_k ^ L ^ R ^ 1
    """
    ands = list(ands)
    outs = list(outs)
    nm, mL, cL, mR, cR, lvl = ands[k]
    shift_m, shift_c = 0, 0
    if mode == 0:
        return ands, outs
    elif mode == 1:
        nL, ncL, nR, ncR = mL ^ mR, cL ^ cR ^ 1, mR, cR
    elif mode == 2:
        nL, ncL, nR, ncR = mL, cL, mL ^ mR, cL ^ cR ^ 1
    elif mode == 3:
        nL, ncL, nR, ncR = mL, cL ^ 1, mR, cR
        shift_m, shift_c = mR, cR
    elif mode == 4:
        nL, ncL, nR, ncR = mL, cL, mR, cR ^ 1
        shift_m, shift_c = mL, cL
    elif mode == 5:
        nL, ncL, nR, ncR = mL ^ mR, cL ^ cR, mR, cR
        shift_m, shift_c = mR, cR
    elif mode == 6:
        nL, ncL, nR, ncR = mL, cL, mL ^ mR, cL ^ cR
        shift_m, shift_c = mL, cL
    elif mode == 7:
        nL, ncL, nR, ncR = mL, cL ^ 1, mR, cR ^ 1
        shift_m, shift_c = mL ^ mR, cL ^ cR ^ 1
    ands[k] = (nm, nL, ncL, nR, ncR, lvl)
    if shift_m or shift_c:
        bit = 1 << (8 + k)
        for j in range(k + 1, len(ands)):
            jnm, jmL, jcL, jmR, jcR, jlvl = ands[j]
            if jmL & bit:
                jmL ^= shift_m; jcL ^= shift_c
            if jmR & bit:
                jmR ^= shift_m; jcR ^= shift_c
            ands[j] = (jnm, jmL, jcL, jmR, jcR, jlvl)
        for o in range(8):
            om, oc = outs[o]
            if om & bit:
                outs[o] = (om ^ shift_m, oc ^ shift_c)
    return ands, outs

def hill_climb_depth(ands, outs, rounds=6):
    cur_a, cur_o = ands, outs
    def score(a, o):
        lb, out_ds, and_ds = min_tree_gd(a, o)
        # Also penalize count of outputs at max depth, sum of out_ds, sum of and_ds, total popcount
        cnt_max = sum(1 for d in out_ds if d == lb)
        pop = sum(mL.bit_count() + mR.bit_count() for _, mL, _, mR, _, _ in a) + sum(m.bit_count() for m, _ in o)
        return (lb, cnt_max, sum(out_ds), sum(and_ds), pop)
    cur_s = score(cur_a, cur_o)
    for _ in range(rounds):
        improved = False
        for k in range(len(cur_a)):
            best_m = 0
            best_s = cur_s
            best_ao = (cur_a, cur_o)
            for m in range(1, 8):
                na, no = apply_gate_transform(cur_a, cur_o, k, m)
                # Keep valid (non-zero masks, no raw single-bit const=1 if avoidable? allow any, check later)
                if na[k][1] == 0 or na[k][3] == 0:
                    continue
                s = score(na, no)
                if s < best_s:
                    best_s = s
                    best_m = m
                    best_ao = (na, no)
            if best_m != 0:
                cur_a, cur_o = best_ao
                cur_s = best_s
                improved = True
        if not improved:
            break
    return cur_s, cur_a, cur_o

for p in [
    "search/nist_cache/aes-sbox-a28-ad4-g153-gd15-xx125-29.circ.txt",
    "search/nist_cache/aes-sbox-a28-ad5-g150-gd15-xx122-23.circ.txt",
    "search/nist_cache/aes-sbox-a35-ad3-g157-gd15-xx122-31.circ.txt",
]:
    mode, cnt, G, gd, mad, ands, outs = extract_skeleton(p)
    best_gd = (999, 999999, 0, 0)
    best_pop = (999999, 999, 0, 0)
    for c in range(1, 256):
        for k in range(8):
            na, no = apply_automorphism(ands, outs, mode, c, k)
            lb, out_ds, _ = min_tree_gd(na, no)
            pop = sum(mL.bit_count() + mR.bit_count() for _, mL, _, mR, _, _ in na) + sum(m.bit_count() for m, _ in no)
            if (lb, sum(out_ds), pop) < (best_gd[0], best_gd[1], 999999):
                best_gd = (lb, sum(out_ds), c, k)
            if (pop, lb) < (best_pop[0], best_pop[1]):
                best_pop = (pop, lb, c, k)
    orig_lb, orig_ds, _ = min_tree_gd(ands, outs)
    print(f"{os.path.basename(p):46s} | orig LB={orig_lb} {orig_ds} | best_auto LB={best_gd[0]} sumD={best_gd[1]} (c={best_gd[2]:#04x}, k={best_gd[3]}) | best_pop={best_pop[0]} (LB={best_pop[1]})")
    # Now hill-climb S3+const transforms starting from best_auto!
    na, no = apply_automorphism(ands, outs, mode, best_gd[2], best_gd[3])
    s_hc, ha, ho = hill_climb_depth(na, no, rounds=8)
    assert verify_skeleton(ha, ho, mode), "HC verify failed!"
    lb2, ds2, _ = min_tree_gd(ha, ho)
    print(f"    -> after S3+const hill-climb: LB={lb2} {ds2} pop={s_hc[4]} (256/256 VERIFIED)")
