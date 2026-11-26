#!/usr/bin/env python3
"""
verify_witnesses.py — Zero-dependency independent scalar referee verifier for
AesSboxMc.lean, Witness29.lean, and Witness30Depth4.lean.

Parses raw hex gate and output masks directly from the .lean source files,
checks strict causality and exact AND-depth, and evaluates all 256 bytes
scalar bit-by-bit against from-scratch GF(2^8) mod 0x11B inversion + FIPS-197 affine.
"""

import re
import sys


def gf_mul(a: int, b: int) -> int:
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        a = ((a << 1) ^ (0x1B if (a & 0x80) else 0)) & 0xFF
        b >>= 1
    return r


def gf_inv(x: int) -> int:
    if x == 0:
        return 0
    for y in range(1, 256):
        if gf_mul(x, y) == 1:
            return y
    raise RuntimeError(f"No inverse for {x}")


def aes_sbox_ref(x: int) -> int:
    y = gf_inv(x)
    r = 0x63
    for i in range(8):
        b = (
            ((y >> i) & 1)
            ^ ((y >> ((i + 4) % 8)) & 1)
            ^ ((y >> ((i + 5) % 8)) & 1)
            ^ ((y >> ((i + 6) % 8)) & 1)
            ^ ((y >> ((i + 7) % 8)) & 1)
        )
        r ^= b << i
    return r


def audit_lean_witness(path: str) -> None:
    txt = open(path, encoding="utf-8").read()
    gates = [
        (int(a, 16), int(b, 16))
        for a, b in re.findall(r"⟨(0x[0-9a-fA-F]+),\s*(0x[0-9a-fA-F]+)⟩", txt)
    ]
    om_blk = txt.split("outMasks := #v[")[1].split("]")[0]
    out_masks = [int(m, 16) for m in re.findall(r"0x[0-9a-fA-F]+", om_blk)]
    assert len(out_masks) == 8, f"{path}: expected 8 outMasks, got {len(out_masks)}"

    depths = [0] * 9
    for k, (l, r) in enumerate(gates):
        bound = 1 << (9 + k)
        assert 0 <= l < bound and 0 <= r < bound, f"{path}: non-causal gate {k}"
        u = l | r
        d = max((depths[i] for i in range(9 + k) if (u >> i) & 1), default=0) + 1
        depths.append(d)

    out_bound = 1 << (9 + len(gates))
    max_d = 0
    for j, m in enumerate(out_masks):
        assert 0 <= m < out_bound, f"{path}: non-causal outMask {j}"
        for i in range(9 + len(gates)):
            if (m >> i) & 1:
                max_d = max(max_d, depths[i])

    for x in range(256):
        wires = [1] + [(x >> i) & 1 for i in range(8)]
        for l, r in gates:
            vl = 0
            vr = 0
            for i, w in enumerate(wires):
                if (l >> i) & 1:
                    vl ^= w
                if (r >> i) & 1:
                    vr ^= w
            wires.append(vl & vr)
        y = 0
        for b in range(8):
            vb = 0
            for i, w in enumerate(wires):
                if (out_masks[b] >> i) & 1:
                    vb ^= w
            y |= vb << b
        exp = aes_sbox_ref(x)
        assert y == exp, f"{path}: mismatch at x=0x{x:02x}: got 0x{y:02x}, expected 0x{exp:02x}"

    print(
        f"[PASS] {path:22s} | AND gates = {len(gates):2d} | AND-depth = {max_d} | "
        f"strict causality = OK | 256/256 FIPS-197 EXACT"
    )


if __name__ == "__main__":
    targets = sys.argv[1:] or ["AesSboxMc.lean", "Witness29.lean", "Witness30Depth4.lean"]
    for p in targets:
        audit_lean_witness(p)
