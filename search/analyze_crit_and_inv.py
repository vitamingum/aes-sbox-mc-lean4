#!/usr/bin/env python3
"""Inspect critical path of aes-sbox-a35-ad3-g157-gd15 for GD=15->14 surgical reduction,
and check InvSbox tree_GD_LB across all 7 NIST aes-invsbox circuits!"""
import heapq, os

def gf_mul(a, b):
    r = 0
    for _ in range(8):
        if b & 1: r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi: a ^= 0x1B
        b >>= 1
    return r

def gf_inv(x):
    if x == 0: return 0
    r, b, e = 1, x, 254
    while e:
        if e & 1: r = gf_mul(r, b)
        b = gf_mul(b, b); e >>= 1
    return r

def aes_sbox(x):
    inv = gf_inv(x)
    y = inv
    for s in (1, 2, 3, 4): y ^= ((inv << s) | (inv >> (8 - s))) & 0xFF
    return y ^ 0x63

SBOX = [aes_sbox(x) for x in range(256)]
INVSBOX = [0] * 256
for x, y in enumerate(SBOX): INVSBOX[y] = x

def huff(mask, wd):
    ds = [wd[i] for i in range(64) if (mask >> i) & 1]
    if not ds: return 0
    heapq.heapify(ds)
    while len(ds) > 1:
        a = heapq.heappop(ds); b = heapq.heappop(ds)
        heapq.heappush(ds, max(a, b) + 1)
    return ds[0]

def inspect(path, target_lut):
    lines = [l.strip() for l in open(path).read().splitlines() if l.strip()]
    in_pref, out_pref = "U", "S"
    for l in lines:
        if l.startswith("Inputs:"):
            tok = l.split()[1].split(":")[0]
            in_pref = tok.rstrip("0123456789")
        elif l.startswith("Outputs:"):
            tok = l.split()[1].split(":")[0]
            out_pref = tok.rstrip("0123456789")
    in_slp = False
    wmap = {f"{in_pref}{i}": i for i in range(8)}
    gates = []
    for l in lines:
        if l == "begin SLP": in_slp = True; continue
        if l == "end SLP": break
        if not in_slp or l.startswith("%") or l.startswith("#"): continue
        p = l.split()
        if len(p) >= 4 and p[0] in ("XOR", "XNOR", "AND"):
            w = 8 + len(gates)
            gates.append((p[0], wmap[p[2]], wmap[p[3]], p[1]))
            wmap[p[1]] = w
    outs = [wmap[f"{out_pref}{i}"] for i in range(8)]
    # Verify MSB-first or LSB-first
    mode = None
    for m in ("MSB", "LSB"):
        ok = True
        for x in range(256):
            v = [(x >> (7 - i if m == "MSB" else i)) & 1 for i in range(8)]
            for op, a, b, _ in gates:
                v.append((v[a] ^ v[b]) if op == "XOR" else (1 ^ v[a] ^ v[b]) if op == "XNOR" else (v[a] & v[b]))
            y = sum(v[outs[i]] << (7 - i if m == "MSB" else i) for i in range(8))
            if y != target_lut[x]: ok = False; break
        if ok: mode = m; break
    assert mode is not None, f"Verify failed on {path}"
    N = 8 + len(gates)
    d = [0] * N; ad = [0] * N; mask = [0] * N
    for i in range(8): mask[i] = 1 << i
    ands = []
    for k, (op, a, b, nm) in enumerate(gates):
        w = 8 + k
        d[w] = max(d[a], d[b]) + 1
        ad[w] = max(ad[a], ad[b]) + (1 if op == "AND" else 0)
        if op == "AND":
            ands.append((w, mask[a], mask[b]))
            mask[w] = 1 << (8 + len(ands) - 1)
        else:
            mask[w] = mask[a] ^ mask[b]
    wd = [0] * (8 + len(ands))
    for idx, (_, mL, mR) in enumerate(ands):
        wd[8 + idx] = max(huff(mL, wd), huff(mR, wd)) + 1
    out_lb = [huff(mask[o], wd) for o in outs]
    out_act = [d[o] for o in outs]
    # Check how many gates violate need_by(max(out_lb))!
    tgt = max(out_lb)
    nb = [tgt] * N
    for o in outs: nb[o] = min(nb[o], tgt)
    for k in range(len(gates) - 1, -1, -1):
        w = 8 + k; _, a, b, _ = gates[k]
        nb[a] = min(nb[a], nb[w] - 1); nb[b] = min(nb[b], nb[w] - 1)
    viol = [8 + k for k in range(len(gates)) if d[8 + k] > nb[8 + k]]
    viol_and = [w for w in viol if gates[w - 8][0] == "AND"]
    print(f"{os.path.basename(path):48s} | A={len(ands):2d} AD={max(ad[o] for o in outs)} G={len(gates):3d} GD={max(out_act):2d} {out_act} | LB={tgt:2d} {out_lb} | viol({tgt})={len(viol):2d} (ANDs={len(viol_and)})")

print("=== Forward S-box A35/AD3 ===")
inspect("search/nist_cache/aes-sbox-a35-ad3-g157-gd15-xx122-31.circ.txt", SBOX)
print("\n=== Inverse S-box (all 7 NIST circuits) ===")
for fn in [
    "aes-invsbox-a28-ad4-g135-gd20-xx107-35.circ.txt",
    "aes-invsbox-a28-ad4-g156-gd15-xx128-28.circ.txt",
    "aes-invsbox-a28-ad5-g131-gd20-xx103-29.circ.txt",
    "aes-invsbox-a28-ad5-g152-gd15-xx124-18.circ.txt",
    "aes-invsbox-a35-ad3-g151-gd22-xx116-30.circ.txt",
    "aes-invsbox-a35-ad3-g154-gd20-xx119-30.circ.txt",
    "aes-invsbox-a35-ad3-g157-gd15-xx122-27.circ.txt",
]:
    inspect("search/nist_cache/" + fn, INVSBOX)
