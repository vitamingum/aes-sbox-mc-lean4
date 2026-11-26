#!/usr/bin/env python3
"""Analyze NIST A=28 and A=35/AD=3 circuits: verify FIPS-197, extract skeletons,
and compute minimum-depth Huffman bounds across GF(2^8) automorphisms & S3 flips."""
import heapq, os

def gf_mul(a, b):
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

def gf_inv(x):
    if x == 0:
        return 0
    r, base, e = 1, x, 254
    while e:
        if e & 1:
            r = gf_mul(r, base)
        base = gf_mul(base, base)
        e >>= 1
    return r

def aes_sbox(x):
    inv = gf_inv(x)
    y = inv
    for s in (1, 2, 3, 4):
        y ^= ((inv << s) | (inv >> (8 - s))) & 0xFF
    return y ^ 0x63

SBOX = [aes_sbox(x) for x in range(256)]

def parse_ncff(path):
    lines = [l.strip() for l in open(path).read().splitlines() if l.strip()]
    in_slp = False
    gates = []
    for l in lines:
        if l == "begin SLP":
            in_slp = True
            continue
        if l == "end SLP":
            break
        if in_slp and not l.startswith("%") and not l.startswith("#"):
            p = l.split()
            if len(p) >= 4 and p[0] in ("XOR", "XNOR", "AND", "NOT"):
                gates.append((p[0], p[1], p[2], p[3] if len(p) > 3 else None))
    return gates

def extract_skeleton(path):
    gates = parse_ncff(path)
    # Check MSB vs LSB
    mode = None
    for m in ("MSB", "LSB"):
        ok = True
        for x in range(256):
            w = {f"U{i}": (x >> (7 - i if m == "MSB" else i)) & 1 for i in range(8)}
            for op, out, a, b in gates:
                if op == "XOR": w[out] = w[a] ^ w[b]
                elif op == "XNOR": w[out] = 1 ^ w[a] ^ w[b]
                elif op == "AND": w[out] = w[a] & w[b]
            y = 0
            for i in range(8):
                y |= w[f"S{i}"] << (7 - i if m == "MSB" else i)
            if y != SBOX[x]:
                ok = False
                break
        if ok:
            mode = m
            break
    assert mode is not None, f"Failed FIPS-197 check on {path}"

    # Track exact linear form (mask, const) for every wire
    form = {f"U{i}": (1 << i, 0) for i in range(8)}
    depth = {f"U{i}": 0 for i in range(8)}
    adepth = {f"U{i}": 0 for i in range(8)}
    ands = [] # (name, mL, cL, mR, cR, and_lvl)
    cnt = {"AND": 0, "XOR": 0, "XNOR": 0}
    for op, out, a, b in gates:
        cnt[op] += 1
        depth[out] = max(depth[a], depth[b]) + 1
        adepth[out] = max(adepth[a], adepth[b]) + (1 if op == "AND" else 0)
        ma, ca = form[a]
        mb, cb = form[b]
        if op == "XOR":
            form[out] = (ma ^ mb, ca ^ cb)
        elif op == "XNOR":
            form[out] = (ma ^ mb, ca ^ cb ^ 1)
        elif op == "AND":
            idx = len(ands)
            ands.append((out, ma, ca, mb, cb, adepth[out]))
            form[out] = (1 << (8 + idx), 0)
    outs = [form[f"S{i}"] for i in range(8)]
    gd = max(depth[f"S{i}"] for i in range(8))
    mad = max(adepth[f"S{i}"] for i in range(8))
    return mode, cnt, len(gates), gd, mad, ands, outs

def huffman_depth(mask, wire_depths):
    ds = [wire_depths[i] for i in range(64) if (mask >> i) & 1]
    if not ds:
        return 0
    heapq.heapify(ds)
    while len(ds) > 1:
        a = heapq.heappop(ds)
        b = heapq.heappop(ds)
        heapq.heappush(ds, max(a, b) + 1)
    return ds[0]

def min_tree_gd(ands, outs):
    wd = [0] * (8 + len(ands))
    for idx, (_, mL, _, mR, _, _) in enumerate(ands):
        dL = huffman_depth(mL, wd)
        dR = huffman_depth(mR, wd)
        wd[8 + idx] = max(dL, dR) + 1
    out_ds = [huffman_depth(m, wd) for (m, _) in outs]
    return max(out_ds), out_ds, wd[8:]

def apply_automorphism(ands, outs, mode, c, k):
    """Apply GF(2^8) automorphism P(x) = c * x^(2^k), Q(z) = (c * z)^(2^(8-k))."""
    def byte_to_vec(b):
        return [(b >> (7 - i if mode == "MSB" else i)) & 1 for i in range(8)]
    def vec_to_byte(v):
        b = 0
        for i in range(8):
            b |= (v[i] & 1) << (7 - i if mode == "MSB" else i)
        return b
    def frob(x, p):
        r = x
        for _ in range(p % 8):
            r = gf_mul(r, r)
        return r
    def affine_A(x):
        y = x
        for s in (1, 2, 3, 4):
            y ^= ((x << s) | (x >> (8 - s))) & 0xFF
        return y
    # Precompute A_inv
    A_inv = [0] * 256
    for x in range(256):
        A_inv[affine_A(x)] = x

    # M_in: new U_j = linear combo of old U_0..U_7 representing P(x)
    # Specifically, for basis unit vector e_i (bit i of x), compute P(e_i)
    # row_in[j] = mask over input bits U_0..U_7 that yields bit j of P(x)
    row_in = [0] * 8
    for i in range(8):
        e_i = 1 << (7 - i if mode == "MSB" else i)
        p_ei = gf_mul(c, frob(e_i, k))
        v = byte_to_vec(p_ei)
        for j in range(8):
            if v[j]:
                row_in[j] |= (1 << i)

    # M_out: T(y) = A(Q(A_inv(y)))
    # row_out[j] = mask over old S_0..S_7 that yields bit j of T(S)
    row_out = [0] * 8
    for i in range(8):
        e_i = 1 << (7 - i if mode == "MSB" else i)
        t_ei = affine_A(frob(gf_mul(c, A_inv[e_i]), (8 - k) % 8))
        v = byte_to_vec(t_ei)
        for j in range(8):
            if v[j]:
                row_out[j] |= (1 << i)
    c_out_byte = affine_A(frob(gf_mul(c, A_inv[0x63]), (8 - k) % 8)) ^ 0x63
    c_out_vec = byte_to_vec(c_out_byte)

    def map_in_mask(m):
        low = m & 0xFF
        hi = m & ~0xFF
        res = 0
        for j in range(8):
            if (low >> j) & 1:
                res ^= row_in[j]
        return hi | res

    new_ands = [(nm, map_in_mask(mL), cL, map_in_mask(mR), cR, lvl)
                for (nm, mL, cL, mR, cR, lvl) in ands]
    mapped_outs = [(map_in_mask(m), c0) for (m, c0) in outs]
    new_outs = []
    for j in range(8):
        m = 0
        cc = c_out_vec[j]
        for i in range(8):
            if (row_out[j] >> i) & 1:
                m ^= mapped_outs[i][0]
                cc ^= mapped_outs[i][1]
        new_outs.append((m, cc))
    return new_ands, new_outs

def verify_skeleton(ands, outs, mode):
    for x in range(256):
        bits = 0
        for i in range(8):
            if (x >> (7 - i if mode == "MSB" else i)) & 1:
                bits |= (1 << i)
        for idx, (_, mL, cL, mR, cR, _) in enumerate(ands):
            vL = ((bits & mL).bit_count() ^ cL) & 1
            vR = ((bits & mR).bit_count() ^ cR) & 1
            if vL & vR:
                bits |= (1 << (8 + idx))
        y = 0
        for i in range(8):
            m, cc = outs[i]
            vi = ((bits & m).bit_count() ^ cc) & 1
            y |= vi << (7 - i if mode == "MSB" else i)
        if y != SBOX[x]:
            return False
    return True

files = [
    "search/nist_cache/aes-sbox-a28-ad4-g134-gd20-xx106-41.circ.txt",
    "search/nist_cache/aes-sbox-a28-ad4-g141-gd16-xx113-27.circ.txt",
    "search/nist_cache/aes-sbox-a28-ad4-g153-gd15-xx125-29.circ.txt",
    "search/nist_cache/aes-sbox-a28-ad5-g128-gd20-xx100-27.circ.txt",
    "search/nist_cache/aes-sbox-a28-ad5-g150-gd15-xx122-23.circ.txt",
    "search/nist_cache/aes-sbox-a35-ad3-g139-gd27-xx104-38.circ.txt",
    "search/nist_cache/aes-sbox-a35-ad3-g157-gd15-xx122-31.circ.txt",
]

for p in files:
    mode, cnt, G, gd, mad, ands, outs = extract_skeleton(p)
    lb_gd, out_ds, and_ds = min_tree_gd(ands, outs)
    uniq_tgts = set()
    for _, mL, _, mR, _, _ in ands:
        if mL.bit_count() >= 2: uniq_tgts.add(mL)
        if mR.bit_count() >= 2: uniq_tgts.add(mR)
    for m, _ in outs:
        if m.bit_count() >= 2: uniq_tgts.add(m)
    print(f"{os.path.basename(p):46s} | {mode} A={cnt['AND']:2d} AD={mad} G={G:3d} GD={gd:2d} XX={cnt['XOR']+cnt['XNOR']:3d} | uniq_w>=2={len(uniq_tgts):2d} | tree_GD_LB={lb_gd:2d} {out_ds}")

# Check GF(2^8) automorphism minimum-tree GD lower bounds on the 3 key skeletons!
print("\n=== Sweeping all 2,040 GF(2^8) automorphisms for lower tree_GD_LB & lower total popcount ===")
for p in [
    "search/nist_cache/aes-sbox-a28-ad4-g134-gd20-xx106-41.circ.txt",
    "search/nist_cache/aes-sbox-a28-ad5-g128-gd20-xx100-27.circ.txt",
    "search/nist_cache/aes-sbox-a35-ad3-g139-gd27-xx104-38.circ.txt",
]:
    mode, cnt, G, gd, mad, ands, outs = extract_skeleton(p)
    best_gd = (999, 999999, 0, 0)
    best_pop = (999999, 999, 0, 0)
    # verify 1 random automorphism first
    na, no = apply_automorphism(ands, outs, mode, 0x57, 3)
    assert verify_skeleton(na, no, mode), "Automorphism verification failed!"
    for c in range(1, 256):
        for k in range(8):
            na, no = apply_automorphism(ands, outs, mode, c, k)
            lb, _, _ = min_tree_gd(na, no)
            tot_pop = sum(mL.bit_count() + mR.bit_count() for _, mL, _, mR, _, _ in na) + sum(m.bit_count() for m, _ in no)
            if (lb, tot_pop) < (best_gd[0], best_gd[1]):
                best_gd = (lb, tot_pop, c, k)
            if (tot_pop, lb) < (best_pop[0], best_pop[1]):
                best_pop = (tot_pop, lb, c, k)
    orig_pop = sum(mL.bit_count() + mR.bit_count() for _, mL, _, mR, _, _ in ands) + sum(m.bit_count() for m, _ in outs)
    orig_lb, _, _ = min_tree_gd(ands, outs)
    print(f"{os.path.basename(p):46s} | orig(LB={orig_lb:2d}, pop={orig_pop:3d}) | best_GD(LB={best_gd[0]:2d}, pop={best_gd[1]:3d}, c={best_gd[2]:#04x}, k={best_gd[3]}) | best_pop(pop={best_pop[0]:3d}, LB={best_pop[1]:2d}, c={best_pop[2]:#04x}, k={best_pop[3]})")
