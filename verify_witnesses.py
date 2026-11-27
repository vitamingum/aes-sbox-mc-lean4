#!/usr/bin/env python3
"""
verify_witnesses.py — Zero-dependency standalone hostile referee auditor.

Independently checks (without trusting Lean 4 or any external library):
  1. The 5-AND non-bilinear GF(2^2) product-recycling identity on all 64/64 inputs.
  2. Raw hex circuits inside AesSboxMc.lean, Witness29.lean, Witness30Depth4.lean:
     strict causality, exact AND count, exact AND-depth, 256/256 FIPS-197 exactness,
     and absence of sorry / native_decide / custom axioms in Lean code.
  3. Exported Bristol Fashion (.bristol.txt) and NIST SLP (.slp) circuits in circuits/.
"""

import os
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
    """From-scratch FIPS-197 AES S-box: GF(2^8) mod 0x11B inversion + affine (0x63)."""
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


def audit_gf4_identity() -> None:
    """Verify the minimum-literal (39-lit) 5-AND non-bilinear GF(2^2) recycling identity on all 64/64 inputs."""
    for x in range(64):
        a1, a0, b1, b0, d1, d0 = [(x >> i) & 1 for i in range(6)]
        p0 = a1 & b1
        p1 = a0 & b0
        q0 = (a0 ^ b1 ^ b0 ^ d0) & (d1 ^ d0)
        q1 = d1 & (a1 ^ a0 ^ b1 ^ d0)
        q2 = (a1 ^ d1) & (b1 ^ d0)
        q3 = (a0 ^ d0) & (a0 ^ b0 ^ d1)
        q4 = d0 & (a1 ^ b0 ^ d1)
        assert (q3 ^ q4 ^ p1 ^ a0) == ((a1 & d0) ^ (a0 & d1) ^ (a0 & d0))
        assert (q1 ^ q2 ^ p0) == ((a1 & d1) ^ (a1 & d0) ^ (a0 & d1))
        assert (q0 ^ q2 ^ q3 ^ q4 ^ p0 ^ p1 ^ a0 ^ d0) == ((b1 & d0) ^ (b0 & d1) ^ (b0 & d0))
        assert (q0 ^ q3 ^ p1 ^ a0 ^ d0) == ((b1 & d1) ^ (b1 & d0) ^ (b0 & d1))
    print("[PASS] GF(2^2) 5-AND identity | 64/64 inputs EXACT")


def strip_lean_comments(txt: str) -> str:
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
    txt = re.sub(r"--[^\n]*", "", txt)
    return txt


def audit_lean_witness(path: str) -> None:
    txt = open(path, encoding="utf-8").read()
    code_only = strip_lean_comments(txt)
    for bad in ("sorry", "native_decide", "axiom "):
        assert bad not in code_only, f"{path}: forbidden token '{bad}' found in Lean code!"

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
        f"[PASS] {path:34s} | AND={len(gates):2d} | depth={max_d} | "
        f"causal=OK | no-sorry=OK | 256/256 EXACT"
    )


def audit_bristol_fashion(path: str) -> None:
    lines = [ln.strip() for ln in open(path, encoding="utf-8") if ln.strip()]
    n_gates, n_wires = map(int, lines[0].split())
    assert lines[1] == "1 8" and lines[2] == "1 8"
    gate_lines = lines[3:]
    assert len(gate_lines) == n_gates

    parsed = []
    n_and = n_xor = n_inv = 0
    w_depth = [0] * n_wires
    written = set(range(8))
    for ln in gate_lines:
        toks = ln.split()
        op = toks[-1]
        if op == "INV":
            assert toks[0] == "1" and toks[1] == "1"
            a, o = int(toks[2]), int(toks[3])
            assert a in written and o not in written and 0 <= o < n_wires
            w_depth[o] = w_depth[a]
            written.add(o)
            n_inv += 1
            parsed.append(("INV", a, -1, o))
        else:
            assert toks[0] == "2" and toks[1] == "1" and op in ("XOR", "AND")
            a, b, o = int(toks[2]), int(toks[3]), int(toks[4])
            assert a in written and b in written and o not in written and 0 <= o < n_wires
            w_depth[o] = max(w_depth[a], w_depth[b]) + (1 if op == "AND" else 0)
            written.add(o)
            if op == "AND":
                n_and += 1
            else:
                n_xor += 1
            parsed.append((op, a, b, o))

    and_depth = max(w_depth[n_wires - 8 :])
    for x in range(256):
        w = [0] * n_wires
        for i in range(8):
            w[i] = (x >> i) & 1
        for op, a, b, o in parsed:
            if op == "XOR":
                w[o] = w[a] ^ w[b]
            elif op == "AND":
                w[o] = w[a] & w[b]
            else:
                w[o] = w[a] ^ 1
        y = sum(w[n_wires - 8 + i] << i for i in range(8))
        exp = aes_sbox_ref(x)
        assert y == exp, f"{path}: mismatch at x=0x{x:02x}: got 0x{y:02x}, expected 0x{exp:02x}"

    print(
        f"[PASS] {path:34s} | AND={n_and:2d} | depth={and_depth} | "
        f"XOR={n_xor:3d} INV={n_inv:2d} | 256/256 EXACT"
    )


def audit_slp(path: str) -> None:
    ops = []
    n_and = n_xor = n_inv = 0
    depth = {f"x{i}": 0 for i in range(8)}
    for raw in open(path, encoding="utf-8"):
        ln = raw.strip()
        if not ln or ln.startswith("#"):
            continue
        lhs, rhs = [s.strip() for s in ln.split("=", 1)]
        assert lhs not in depth, f"{path}: wire {lhs} redefined"
        if rhs.startswith("~"):
            a = rhs[1:].strip()
            depth[lhs] = depth[a]
            n_inv += 1
            ops.append(("INV", a, None, lhs))
        elif "&" in rhs:
            a, b = [s.strip() for s in rhs.split("&", 1)]
            depth[lhs] = max(depth[a], depth[b]) + 1
            n_and += 1
            ops.append(("AND", a, b, lhs))
        elif "^" in rhs:
            a, b = [s.strip() for s in rhs.split("^", 1)]
            depth[lhs] = max(depth[a], depth[b])
            n_xor += 1
            ops.append(("XOR", a, b, lhs))
        else:
            raise ValueError(f"Unrecognized SLP line: {ln}")

    and_depth = max(depth[f"s{i}"] for i in range(8))
    for x in range(256):
        val = {f"x{i}": (x >> i) & 1 for i in range(8)}
        for op, a, b, o in ops:
            if op == "AND":
                val[o] = val[a] & val[b]
            elif op == "XOR":
                val[o] = val[a] ^ val[b]
            else:
                val[o] = val[a] ^ 1
        y = sum(val[f"s{i}"] << i for i in range(8))
        exp = aes_sbox_ref(x)
        assert y == exp, f"{path}: mismatch at x=0x{x:02x}: got 0x{y:02x}, expected 0x{exp:02x}"

    print(
        f"[PASS] {path:34s} | AND={n_and:2d} | depth={and_depth} | "
        f"XOR={n_xor:3d} INV={n_inv:2d} | 256/256 EXACT"
    )


def aes_invsbox_ref(y: int) -> int:
    """From-scratch FIPS-197 Inverse AES S-box: inverse affine followed by GF(2^8) inversion."""
    z = y ^ 0x63
    a = 0
    for i in range(8):
        b = (
            ((z >> ((i + 2) % 8)) & 1)
            ^ ((z >> ((i + 5) % 8)) & 1)
            ^ ((z >> ((i + 7) % 8)) & 1)
        )
        a |= b << i
    return gf_inv(a)


def audit_lean_slp_witness(path: str, is_inv: bool = False) -> None:
    txt = open(path, encoding="utf-8").read()
    code_only = strip_lean_comments(txt)
    for bad in ("sorry", "native_decide", "axiom "):
        assert bad not in code_only, f"{path}: forbidden token '{bad}' found in Lean code!"

    gates = [
        (op.upper(), int(a), int(b))
        for op, a, b in re.findall(r"⟨\.(xor|xnor|and)\s*,\s*(\d+)\s*,\s*(\d+)⟩", txt)
    ]
    out_blk = txt.split("outs := [")[1].split("]")[0]
    outs = [int(v) for v in re.findall(r"\d+", out_blk)]
    assert len(outs) == 8, f"{path}: expected 8 outs, got {len(outs)}"

    total_n = 8 + len(gates)
    gd_w = [0] * total_n
    ad_w = [0] * total_n
    cnt = {"AND": 0, "XOR": 0, "XNOR": 0}
    for k, (op, a, b) in enumerate(gates):
        w = 8 + k
        assert 0 <= a < w and 0 <= b < w, f"{path}: non-causal gate {k} ({a}, {b})"
        cnt[op] += 1
        gd_w[w] = max(gd_w[a], gd_w[b]) + 1
        ad_w[w] = max(ad_w[a], ad_w[b]) + (1 if op == "AND" else 0)
    for o in outs:
        assert 0 <= o < total_n, f"{path}: output wire {o} out of bounds"
    gd = max(gd_w[o] for o in outs)
    ad = max(ad_w[o] for o in outs)

    ref_fn = aes_invsbox_ref if is_inv else aes_sbox_ref
    for x in range(256):
        vals = [(x >> (7 - i)) & 1 for i in range(8)]
        for op, a, b in gates:
            if op == "XOR":
                vals.append(vals[a] ^ vals[b])
            elif op == "XNOR":
                vals.append(1 ^ vals[a] ^ vals[b])
            else:
                vals.append(vals[a] & vals[b])
        y = sum(vals[outs[i]] << (7 - i) for i in range(8))
        exp = ref_fn(x)
        assert y == exp, f"{path}: mismatch at x=0x{x:02x}: got 0x{y:02x}, expected 0x{exp:02x}"

    kind = "INV" if is_inv else "FWD"
    print(
        f"[PASS] {path:34s} | {kind} A={cnt['AND']:2d} AD={ad} G={len(gates):3d} GD={gd:2d} "
        f"XX={cnt['XOR']+cnt['XNOR']:3d} (X={cnt['XOR']:3d}, XN={cnt['XNOR']:2d}) | no-sorry=OK | 256/256 EXACT"
    )


def audit_ncff(path: str) -> None:
    is_inv = "invsbox" in os.path.basename(path).lower()
    in_pref, out_pref = "U", "S"
    raw_lines = [ln.strip() for ln in open(path, encoding="utf-8") if ln.strip()]
    for ln in raw_lines:
        if ln.startswith("Inputs:"):
            in_pref = ln.split()[1].split(":")[0].rstrip("0123456789")
        elif ln.startswith("Outputs:"):
            out_pref = ln.split()[1].split(":")[0].rstrip("0123456789")
    in_slp = False
    wmap = {f"{in_pref}{i}": i for i in range(8)}
    gates = []
    for ln in raw_lines:
        if ln == "begin SLP":
            in_slp = True
            continue
        if ln == "end SLP":
            break
        if not in_slp or ln.startswith("%") or ln.startswith("#"):
            continue
        toks = ln.split()
        op, out, a, b = toks[0], toks[1], toks[2], toks[3]
        assert op in ("AND", "XOR", "XNOR"), f"{path}: unexpected gate op {op}"
        assert out not in wmap, f"{path}: wire {out} redefined"
        w = 8 + len(gates)
        gates.append((op, wmap[a], wmap[b]))
        wmap[out] = w

    outs = [wmap[f"{out_pref}{i}"] for i in range(8)]
    total_n = 8 + len(gates)
    gd_w = [0] * total_n
    ad_w = [0] * total_n
    cnt = {"AND": 0, "XOR": 0, "XNOR": 0}
    for k, (op, a, b) in enumerate(gates):
        w = 8 + k
        assert 0 <= a < w and 0 <= b < w
        cnt[op] += 1
        gd_w[w] = max(gd_w[a], gd_w[b]) + 1
        ad_w[w] = max(ad_w[a], ad_w[b]) + (1 if op == "AND" else 0)
    gd = max(gd_w[o] for o in outs)
    ad = max(ad_w[o] for o in outs)

    ref_fn = aes_invsbox_ref if is_inv else aes_sbox_ref
    for x in range(256):
        vals = [(x >> (7 - i)) & 1 for i in range(8)]
        for op, a, b in gates:
            if op == "XOR":
                vals.append(vals[a] ^ vals[b])
            elif op == "XNOR":
                vals.append(1 ^ vals[a] ^ vals[b])
            else:
                vals.append(vals[a] & vals[b])
        y = sum(vals[outs[i]] << (7 - i) for i in range(8))
        exp = ref_fn(x)
        assert y == exp, f"{path}: mismatch at x=0x{x:02x}: got 0x{y:02x}, expected 0x{exp:02x}"

    kind = "INV" if is_inv else "FWD"
    print(
        f"[PASS] {os.path.basename(path):46s} | {kind} A={cnt['AND']:2d} AD={ad} G={len(gates):3d} GD={gd:2d} "
        f"XX={cnt['XOR']+cnt['XNOR']:3d} (X={cnt['XOR']:3d}, XN={cnt['XNOR']:2d}) | 256/256 EXACT"
    )


if __name__ == "__main__":
    audit_gf4_identity()
    for lean_f in ("AesSboxMc.lean", "Witness29.lean", "Witness30Depth4.lean"):
        audit_lean_witness(lean_f)
    for lean_slp, is_inv in (
        ("WitnessA35D3G166GD14.lean", False),
        ("WitnessA35D3G180GD13.lean", False),
        ("WitnessA35D3G140GD25.lean", False),
        ("WitnessA28G127.lean", False),
        ("WitnessA28D4G174GD14.lean", False),
        ("WitnessInvA35D3G171GD13.lean", True),
        ("WitnessInvA35D3G147GD26.lean", True),
        ("WitnessInvA28D4G186GD14.lean", True),
    ):
        audit_lean_slp_witness(lean_slp, is_inv=is_inv)
    for stem in ("aes_sbox_29_d5", "aes_sbox_30_d4"):
        bf = os.path.join("circuits", f"{stem}.bristol.txt")
        slp = os.path.join("circuits", f"{stem}.slp")
        if os.path.exists(bf):
            audit_bristol_fashion(bf)
        if os.path.exists(slp):
            audit_slp(slp)
    for fn in sorted(os.listdir("circuits")):
        if fn.endswith(".circ.txt"):
            audit_ncff(os.path.join("circuits", fn))
