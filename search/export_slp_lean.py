#!/usr/bin/env python3
"""Export verified NCFF-0.1-2026 {AND, XOR, XNOR} circuits into:
  1. Kernel-verified Lean 4 witness modules (importing AesSboxSlp, using `decide +kernel`
     and ending with `#print axioms`), and
  2. Clean NCFF-0.1-2026 `.circ.txt` files in `circuits/`.
"""
import os, sys

def gf_mul(a, b):
    r = 0
    for _ in range(8):
        if b & 1: r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi: a ^= 0x1B
        b >>= 1
    return r

def aes_sbox(x):
    inv = 0
    if x != 0:
        r, base, e = 1, x, 254
        while e:
            if e & 1: r = gf_mul(r, base)
            base = gf_mul(base, base); e >>= 1
        inv = r
    y = inv
    for s in (1, 2, 3, 4):
        y ^= ((inv << s) | (inv >> (8 - s))) & 0xFF
    return y ^ 0x63

SBOX = [aes_sbox(x) for x in range(256)]

def parse_and_verify_ncff(path):
    lines = [l.strip() for l in open(path, encoding="utf-8").read().splitlines() if l.strip()]
    in_slp = False
    wmap = {f"U{i}": i for i in range(8)}
    gates = [] # (op, in1, in2, out_name)
    for l in lines:
        if l == "begin SLP": in_slp = True; continue
        if l == "end SLP": break
        if not in_slp or l.startswith("%") or l.startswith("#"): continue
        p = l.split()
        if len(p) >= 4 and p[0] in ("XOR", "XNOR", "AND"):
            op, out, a, b = p[0], p[1], p[2], p[3]
            w = 8 + len(gates)
            gates.append((op, wmap[a], wmap[b], out))
            wmap[out] = w
    outs = [wmap[f"S{i}"] for i in range(8)]
    # Verify 256/256 MSB-first against FIPS-197
    for x in range(256):
        vals = [(x >> (7 - i)) & 1 for i in range(8)]
        for op, a, b, _ in gates:
            if op == "XOR": vals.append(vals[a] ^ vals[b])
            elif op == "XNOR": vals.append(1 ^ vals[a] ^ vals[b])
            else: vals.append(vals[a] & vals[b])
        y = 0
        for i in range(8):
            y |= vals[outs[i]] << (7 - i)
        assert y == SBOX[x], f"Mismatch at x={x:#04x}: got {y:#04x}, expected {SBOX[x]:#04x}"
    # Compute exact metrics
    d = [0] * (8 + len(gates))
    ad = [0] * (8 + len(gates))
    cnt = {"AND": 0, "XOR": 0, "XNOR": 0}
    for idx, (op, a, b, _) in enumerate(gates):
        cnt[op] += 1
        d[8 + idx] = max(d[a], d[b]) + 1
        ad[8 + idx] = max(ad[a], ad[b]) + (1 if op == "AND" else 0)
    G = len(gates)
    A = cnt["AND"]
    X = cnt["XOR"]
    XN = cnt["XNOR"]
    GD = max(d[o] for o in outs)
    AD = max(ad[o] for o in outs)
    return gates, outs, {"A": A, "AD": AD, "G": G, "GD": GD, "XX": X + XN, "X": X, "XN": XN}

def write_lean_witness(ncff_path, lean_path, mod_name, circ_name, thm_name, header_note):
    gates, outs, m = parse_and_verify_ncff(ncff_path)
    op_map = {"XOR": ".xor", "XNOR": ".xnor", "AND": ".and"}
    gate_lines = []
    for idx, (op, a, b, nm) in enumerate(gates):
        comma = "," if idx + 1 < len(gates) else ""
        gate_lines.append(f"    ⟨{op_map[op]:5s}, {a:3d}, {b:3d}⟩{comma} -- w{8+idx}: {nm}")
    out_str = ", ".join(str(o) for o in outs)
    src = f"""import AesSboxSlp

/-!
# {mod_name}: Kernel-Verified AES S-Box SLP ({m['A']} AND, AD={m['AD']}, G={m['G']}, GD={m['GD']})

{header_note}

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`      = {m['A']}
- `AND depth (AD)`= {m['AD']}
- `#Gates (G)`    = {m['G']} ({m['A']} AND + {m['X']} XOR + {m['XN']} XNOR; 0 NOT gates)
- `Gate depth (GD)` = {m['GD']}
- `256/256` exact agreement with FIPS-197 (`aesSboxLut` and algebraic `GF(2^8)` `aesSboxAlg`).
-/

namespace {mod_name}

open AesSboxMc AesSboxSlp

def {circ_name} : SlpCircuit where
  gates := [
{chr(10).join(gate_lines)}
  ]
  outs := [{out_str}]

theorem {thm_name} :
    IsAesSboxSlp {circ_name} {m['A']} {m['AD']} {m['G']} {m['GD']} := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

theorem {thm_name}_alg :
    ∀ x : BitVec 8, {circ_name}.eval x = aesSboxAlg x :=
  {thm_name}.eq_alg

#print axioms {thm_name}

end {mod_name}
"""
    with open(lean_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(src)
    print(f"[EXPORT] {lean_path} | A={m['A']} AD={m['AD']} G={m['G']} GD={m['GD']} XX={m['XX']} (X={m['X']}, XN={m['XN']})")
    return m

if __name__ == "__main__":
    pass
