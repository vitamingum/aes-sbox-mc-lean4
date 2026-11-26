#!/usr/bin/env python3
"""Check ALL 35 rank-2 quadratic forms g0(Delta) and ALL 63 quadratic forms in Delta
against the 76-dim quadratic monomial span of (X, D) in a28-ad4 for a 9+5+13=27 AND bridge!"""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from attack_27_bridge import (
    extract_a28_ad4_anf_model, gf2_rank, ONE
)

def build_basis(vecs):
    piv = {}
    for v in vecs:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return piv

def reduce_v(piv, v):
    x = v
    while x:
        b = x.bit_length() - 1
        if b in piv:
            x ^= piv[b]
        else:
            break
    return x

def in_span(piv, v):
    return reduce_v(piv, v) == 0

def main():
    X_tts, l1_tts, delta_4, D_tts, mid_tts, last, s_tts = extract_a28_ad4_anf_model()
    V12 = X_tts + D_tts
    monos = [ONE] + V12 + [V12[i] & V12[j] for i in range(12) for j in range(i + 1, 12)]
    B_mono = build_basis(monos)
    print(f"[INFO] 12-var Q(X,D) rank = {len(B_mono)}/79")

    # Enumerate ALL 35 rank-2 quadratic forms L1(Delta) & L2(Delta) mod (1, Delta)
    B_1del = build_basis([ONE] + delta_4)
    seen_r2 = set()
    r2_forms = []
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
            if red not in seen_r2:
                seen_r2.add(red)
                r2_forms.append((m1, m2, prod))
    print(f"[INFO] Unique rank-2 quadratic forms in Delta: {len(r2_forms)}")

    r2_in_mono = [(m1, m2, p) for (m1, m2, p) in r2_forms if in_span(B_mono, p)]
    print(f"[CHECK] Rank-2 forms in 76-dim Q(X,D) span: {len(r2_in_mono)}/35")

    # Check ALL 63 nonzero quadratic forms in Delta
    qdel = [delta_4[i] & delta_4[j] for i in range(4) for j in range(i + 1, 4)]
    cnt_all = 0
    cnt_r2 = 0
    cnt_r4 = 0
    for mask in range(1, 64):
        v = 0
        for i in range(6):
            if (mask >> i) & 1: v ^= qdel[i]
        if in_span(B_mono, v):
            cnt_all += 1
            if reduce_v(B_1del, v) in seen_r2:
                cnt_r2 += 1
            else:
                cnt_r4 += 1
    print(f"[CHECK] ALL 63 nonzero Q(Delta) forms in Q(X,D) span: {cnt_all}/63 (rank-2: {cnt_r2}, rank-4: {cnt_r4})")

    # Check a12 itself!
    a12 = mid_tts[2]
    print(f"[CHECK] a12 in Q(X,D): {in_span(B_mono, a12)}")
    B_with_l1_l4 = build_basis([ONE] + V12 + l1_tts + [a[7] for a in last])
    uncov = [i for i in range(8) if not in_span(B_with_l1_l4, s_tts[i])]
    print(f"[CHECK] Outputs uncovered by (1,X,D,L1,L4) without a12: {len(uncov)}/8 ({uncov})")
    # Check if ANY of the 35 rank-2 forms closes uncov directly (with frozen L4)!
    for (m1, m2, p) in r2_forms:
        B_try = build_basis([ONE] + V12 + l1_tts + [a[7] for a in last] + [p])
        u2 = [i for i in range(8) if not in_span(B_try, s_tts[i])]
        if len(u2) == 0:
            print(f"  >>> INSTANT 27-AND HIT with frozen L4! m1={m1:04b} m2={m2:04b} <<<")

if __name__ == "__main__":
    main()
