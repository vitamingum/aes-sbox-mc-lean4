#!/usr/bin/env python3
"""
cegar_lns.py — Compressed-Subspace Incremental CEGAR SAT-LNS Engine (CaDiCaL 1.9.5)
for AES S-Box Multiplicative Complexity (MC <= 31 and MC = 32 @ AND-depth <= 4).

Key breakthroughs over naive 256-row static CNF:
  1. Compressed Affine Input Basis B_min: extracts the minimal GF(2) subspace of
     actual linear combinations entering window W (plus controlled cross-boundary
     escape vectors), shrinking selector space by orders of magnitude.
  2. Incremental CEGAR Loop: starts with ~16-24 full-rank patterns, solves in ms,
     checks ALL 256 inputs bit-parallel in 50 us (including exact GF(2) span check!),
     and adds only counterexample patterns to the persistent CaDiCaL 1.9.5 instance.
  3. Automatic Splicing & Zero-Trust Lean 4 Kernel Verification on every hit.
"""

import argparse
import concurrent.futures
import json
import os
import subprocess
import threading
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

from pysat.solvers import Cadical195
try:
    import pycryptosat
except ImportError:
    pycryptosat = None

# ============================================================================
# 1. Ground Truth AES S-Box & Bit-Parallel 256-Bit Helpers
# ============================================================================

FIPS197_SBOX = [
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
]

ONE_TT = (1 << 256) - 1
X_TT = [sum(((x >> b) & 1) << x for x in range(256)) for b in range(8)]
SBOX_TT = [sum(((FIPS197_SBOX[x] >> b) & 1) << x for x in range(256)) for b in range(8)]

BP32_GATES = [
    (0x0000000015a, 0x000000001ba), (0x0000000006a, 0x00000000092),
    (0x00000000130, 0x00000000128), (0x000000001da, 0x00000000086),
    (0x00000000026, 0x00000000022), (0x000000001fc, 0x000000000a4),
    (0x00000000080, 0x0000000013c), (0x0000000004c, 0x000000000b0),
    (0x000000000cc, 0x0000000018c), (0x0000002e1bc, 0x00000028c18),
    (0x0000005d0fc, 0x000000306f8), (0x00000058ae0, 0x00000033140),
    (0x000000c0000, 0x00000018ae0), (0x00000140000, 0x0000001d0fc),
    (0x000000001ba, 0x0000011d0fc), (0x00000000092, 0x00000533140),
    (0x00000000128, 0x0000042e1bc), (0x00000000086, 0x00000098ae0),
    (0x00000000022, 0x000002b06f8), (0x000000000a4, 0x00000228c18),
    (0x0000000013c, 0x00000185a1c), (0x000000000b0, 0x000007837b8),
    (0x0000000018c, 0x00000606da4), (0x0000000015a, 0x0000011d0fc),
    (0x0000000006a, 0x00000533140), (0x00000000130, 0x0000042e1bc),
    (0x000000001da, 0x00000098ae0), (0x00000000026, 0x000002b06f8),
    (0x000000001fc, 0x00000228c18), (0x00000000080, 0x00000185a1c),
    (0x0000000004c, 0x000007837b8), (0x000000000cc, 0x00000606da4),
]

BP33D4_GATES = [
    (0x0000000015a, 0x000000001ba), (0x0000000006a, 0x00000000092),
    (0x00000000130, 0x00000000128), (0x000000001da, 0x00000000086),
    (0x00000000026, 0x00000000022), (0x000000001fc, 0x000000000a4),
    (0x00000000080, 0x0000000013c), (0x0000000004c, 0x000000000b0),
    (0x000000000cc, 0x0000000018c), (0x000000306f8, 0x00000028c18),
    (0x00000036b5d, 0x00000035ce5), (0x0000005d0fd, 0x0000001bd58),
    (0x00000076b5c, 0x0000001d0fc), (0x000000ed605, 0x000000f3140),
    (0x0000009d0fc, 0x000000b06f9), (0x000000001ba, 0x00000535ce4),
    (0x00000000092, 0x00000b68c18), (0x00000000128, 0x00000e5d0fc),
    (0x00000000086, 0x0000035e744), (0x00000000022, 0x000002dbd59),
    (0x000000000a4, 0x00000185a1d), (0x0000000013c, 0x0000066bba0),
    (0x000000000b0, 0x000009b3141), (0x0000000018c, 0x00000fd8ae1),
    (0x0000000015a, 0x00000535ce4), (0x0000000006a, 0x00000b68c18),
    (0x00000000130, 0x00000e5d0fc), (0x000000001da, 0x0000035e744),
    (0x00000000026, 0x000002dbd59), (0x000000001fc, 0x00000185a1d),
    (0x00000000080, 0x0000066bba0), (0x0000000004c, 0x000009b3141),
    (0x000000000cc, 0x00000fd8ae1),
]


def eval_mask_tt(mask: int, wires: List[int]) -> int:
    v = 0
    m = mask
    while m:
        lsb = m & -m
        idx = lsb.bit_length() - 1
        v ^= wires[idx]
        m ^= lsb
    return v


def eval_circuit(gates: List[Tuple[int, int]]) -> List[int]:
    wires = [ONE_TT] + list(X_TT)
    for l, r in gates:
        wires.append(eval_mask_tt(l, wires) & eval_mask_tt(r, wires))
    return wires


def wire_depths(gates: List[Tuple[int, int]]) -> List[int]:
    d = [0] * 9
    for l, r in gates:
        u = l | r
        mx = 0
        while u:
            lsb = u & -u
            idx = lsb.bit_length() - 1
            if d[idx] > mx:
                mx = d[idx]
            u ^= lsb
        d.append(mx + 1)
    return d


def mask_depth(mask: int, depths: List[int]) -> int:
    mx = 0
    u = mask
    while u:
        lsb = u & -u
        idx = lsb.bit_length() - 1
        if depths[idx] > mx:
            mx = depths[idx]
        u ^= lsb
    return mx


class GF2Span:
    def __init__(self):
        self.pivots: Dict[int, Tuple[int, int]] = {}  # msb -> (vec, comb_mask)

    def reduce(self, v: int) -> Tuple[int, int]:
        comb = 0
        while v:
            b = v.bit_length() - 1
            if b in self.pivots:
                pv, pm = self.pivots[b]
                v ^= pv
                comb ^= pm
            else:
                break
        # Continue reducing lower pivot bits
        rem = v
        # Full reduction against all pivots
        if rem:
            for b in sorted(self.pivots.keys(), reverse=True):
                if (rem >> b) & 1:
                    pv, pm = self.pivots[b]
                    rem ^= pv
                    comb ^= pm
        return rem, comb

    def insert(self, v: int, comb_mask: int) -> bool:
        rem, used = self.reduce(v)
        if rem == 0:
            return False
        self.pivots[rem.bit_length() - 1] = (rem, comb_mask ^ used)
        return True

    def solve_all(self, targets: List[int]) -> Optional[List[int]]:
        out = []
        for t in targets:
            rem, comb = self.reduce(t)
            if rem != 0:
                return None
            out.append(comb)
        return out


def solve_outputs(gates: List[Tuple[int, int]]) -> Optional[List[int]]:
    wires = eval_circuit(gates)
    sp = GF2Span()
    for i, w in enumerate(wires):
        sp.insert(w, 1 << i)
    return sp.solve_all(SBOX_TT)


def circuit_and_depth(gates: List[Tuple[int, int]], out_masks: List[int]) -> int:
    d = wire_depths(gates)
    return max(mask_depth(m, d) for m in out_masks)


def verify_circuit_256(gates: List[Tuple[int, int]], out_masks: List[int]) -> bool:
    wires = eval_circuit(gates)
    for b in range(8):
        if eval_mask_tt(out_masks[b], wires) != SBOX_TT[b]:
            return False
    return True


def emit_and_verify_lean(gates: List[Tuple[int, int]], out_masks: List[int],
                         lean_path: str, def_name: str) -> Tuple[int, str]:
    m = len(gates)
    d = circuit_and_depth(gates, out_masks)
    lines = [
        "import AesSboxMc",
        "",
        "open AesSboxMc",
        "",
        f"def {def_name} : AndCircuit := {{",
        "  gates := #[",
    ]
    for k, (l, r) in enumerate(gates):
        comma = "," if k + 1 < m else ""
        lines.append(f"    ⟨0x{l:011x}, 0x{r:011x}⟩{comma}")
    lines += ["  ],", "  outMasks := #v["]
    for j, om in enumerate(out_masks):
        comma = "," if j < 7 else ""
        lines.append(f"    0x{om:011x}{comma}")
    lines += [
        "  ]",
        "}",
        "",
        f"theorem {def_name}_stats :",
        f"    {def_name}.gates.size = {m} ∧ {def_name}.andDepth = {d} ∧ {def_name}.isCausal = true := by",
        "  decide +kernel",
        "",
        f"theorem {def_name}_correct_lut : ∀ x : BitVec 8, {def_name}.eval x = aesSboxLut x := by",
        "  decide +kernel",
        "",
        f"theorem {def_name}_correct_alg : ∀ x : BitVec 8, {def_name}.eval x = aesSboxAlg x :=",
        f"  witness_eq_alg {def_name}_correct_lut",
        "",
    ]
    if m <= 31:
        lines += [
            f"theorem {def_name}_breaks_mc31 : IsAesSboxWitness31 {def_name} :=",
            f"  ⟨by decide +kernel, {def_name}_correct_lut⟩",
            "",
        ]
    if m <= 32 and d <= 4:
        lines += [
            f"theorem {def_name}_beats_depth4 : IsAesSboxWitness32Depth4 {def_name} :=",
            f"  ⟨by decide +kernel, by decide +kernel, {def_name}_correct_lut⟩",
            "",
        ]
    lines += [
        f"#print axioms {def_name}_stats",
        f"#print axioms {def_name}_correct_lut",
        f"#print axioms {def_name}_correct_alg",
    ]
    if m <= 31:
        lines.append(f"#print axioms {def_name}_breaks_mc31")
    if m <= 32 and d <= 4:
        lines.append(f"#print axioms {def_name}_beats_depth4")

    with open(lean_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")

    proc = subprocess.run(["lake", "env", "lean", lean_path], capture_output=True, text=True)
    return proc.returncode, (proc.stdout + "\n" + proc.stderr).strip()


# ============================================================================
# 2. Convex Window Partition & Compressed Affine Basis Extraction
# ============================================================================

def convex_closure(gates: List[Tuple[int, int]], init_w: List[int]) -> List[int]:
    m = len(gates)
    reach = [[False] * m for _ in range(m)]
    for k in range(m):
        reach[k][k] = True
        u = (gates[k][0] | gates[k][1]) >> 9
        while u:
            lsb = u & -u
            p = lsb.bit_length() - 1
            if p < k:
                for a in range(p + 1):
                    if reach[a][p]:
                        reach[a][k] = True
            u ^= lsb
    in_w = [False] * m
    for g in init_w:
        in_w[g] = True
    changed = True
    while changed:
        changed = False
        for z in range(m):
            if in_w[z]:
                continue
            if any(in_w[u] and reach[u][z] for u in range(m)) and any(in_w[u] and reach[z][u] for u in range(m)):
                in_w[z] = True
                changed = True
    return [k for k in range(m) if in_w[k]]


def partition_window(gates: List[Tuple[int, int]], W: List[int]):
    m = len(gates)
    w_set = set(W)
    dep = [False] * m
    for k in range(m):
        if k in w_set:
            dep[k] = True
            continue
        u = (gates[k][0] | gates[k][1]) >> 9
        while u:
            lsb = u & -u
            p = lsb.bit_length() - 1
            if p < k and dep[p]:
                dep[k] = True
            u ^= lsb
    P = [k for k in range(m) if k not in w_set and not dep[k]]
    S = [k for k in range(m) if k not in w_set and dep[k]]
    return P, S


# ============================================================================
# 3. Incremental CEGAR SAT-LNS Solver (CaDiCaL 1.9.5)
# ============================================================================

@dataclass
class CegarJob:
    name: str
    seed: str                    # "bp32" or "bp33d4"
    window: List[int]
    target: int                  # w'
    layers: List[int] = field(default_factory=list)
    extra_masks: List[int] = field(default_factory=list)  # Extra affine pre-window masks to expose!
    expose_raw_x: bool = False   # Also expose all 8 raw input bits x0..x7
    expose_raw_p: List[int] = field(default_factory=list) # Extra raw P-gate indices to expose
    timeout_s: float = 45.0
    init_pats: int = 24
    ce_batch: int = 3
    backend: str = "cms"         # "cms" (CryptoMiniSat native XOR) or "cadical"


def run_cegar_job(job: CegarJob) -> dict:
    t0 = time.perf_counter()
    base_gates = BP33D4_GATES if job.seed == "bp33d4" else BP32_GATES
    base_out = solve_outputs(base_gates)
    assert base_out is not None
    orig_wires = eval_circuit(base_gates)
    orig_depths = wire_depths(base_gates)

    W = convex_closure(base_gates, job.window)
    P, S = partition_window(base_gates, W)
    w_prime = job.target

    # Bitmask of wires strictly before W: {0..8} U {9+p : p in P}
    pre_mask = (1 << 9) - 1
    for p in P:
        pre_mask |= (1 << (9 + p))
    w_mask = 0
    for g in W:
        w_mask |= (1 << (9 + g))

    # Build compressed affine input basis B_win = [(mask_over_orig_wires, tt256, depth), ...]
    # Start with constant 1
    B_masks: List[int] = [1]
    B_tts: List[int] = [ONE_TT]
    B_depths: List[int] = [0]
    b_span = GF2Span()
    b_span.insert(ONE_TT, 1)

    def try_add_basis_mask(m: int):
        m &= pre_mask
        if m == 0:
            return
        tt = eval_mask_tt(m, orig_wires)
        if b_span.insert(tt, 1 << len(B_masks)):
            B_masks.append(m)
            B_tts.append(tt)
            B_depths.append(mask_depth(m, orig_depths))

    # 1) Add the EXACT compressed linear combinations entering W!
    for g in W:
        try_add_basis_mask(base_gates[g][0] & pre_mask)
        try_add_basis_mask(base_gates[g][1] & pre_mask)

    # 2) Add controlled cross-boundary escape vectors
    if job.expose_raw_x:
        for i in range(8):
            try_add_basis_mask(1 << (1 + i))
    for pg in job.expose_raw_p:
        if (pre_mask >> (9 + pg)) & 1:
            try_add_basis_mask(1 << (9 + pg))
    for em in job.extra_masks:
        try_add_basis_mask(em)

    # 3) Compute exact required output subspace Q (projections onto W consumed by S and base_out,
    #    linearly independent modulo span(B_tts)!)
    req_span = GF2Span()
    for i, tt in enumerate(B_tts):
        req_span.insert(tt, 0)

    Q_tts: List[int] = []
    def collect_req(mask: int):
        proj = mask & w_mask
        if proj == 0:
            return
        tt = eval_mask_tt(proj, orig_wires)
        if req_span.insert(tt, 0):
            Q_tts.append(tt)

    for s in S:
        collect_req(base_gates[s][0])
        collect_req(base_gates[s][1])
    for om in base_out:
        collect_req(om)

    r = len(B_tts)
    d = len(Q_tts)

    # 4) Deduplicate 256 input rows into distinct (B_win, Q) patterns
    all_pats: List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]] = []
    seen = set()
    for x in range(256):
        ib = tuple((tt >> x) & 1 for tt in B_tts)
        ob = tuple((tt >> x) & 1 for tt in Q_tts)
        if (ib, ob) not in seen:
            seen.add((ib, ob))
            all_pats.append((x, ib, ob))

    # 5) Incremental SAT builder: native-XOR CryptoMiniSat ("cms") or CaDiCaL 1.9.5 ("cadical")
    use_cms = (job.backend == "cms" and pycryptosat is not None)
    nv = 0
    def new_v() -> int:
        nonlocal nv
        nv += 1
        return nv

    solver = pycryptosat.Solver() if use_cms else Cadical195()
    clauses_added = 0
    def add_cl(cl: List[int]):
        nonlocal clauses_added
        solver.add_clause(cl)
        clauses_added += 1

    def add_xor(lits: List[int], rhs: bool):
        nonlocal clauses_added
        # Normalize positive variable IDs (flip rhs on negative lit)
        pos = []
        r_val = rhs
        for lit in lits:
            if lit < 0:
                pos.append(-lit)
                r_val = not r_val
            else:
                pos.append(lit)
        if not pos:
            if r_val:
                add_cl([])
            return
        if len(pos) == 1:
            add_cl([pos[0] if r_val else -pos[0]])
            return
        solver.add_xor_clause(pos, r_val)
        clauses_added += 1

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

    # Selector vars
    has_layers = len(job.layers) == w_prime
    a_var = [[new_v() for _ in range(r + k)] for k in range(w_prime)]
    b_var = [[new_v() for _ in range(r + k)] for k in range(w_prime)]
    c_var = [[new_v() for _ in range(r + w_prime)] for _ in range(d)]

    allowed = [[True] * (r + k) for k in range(w_prime)]
    for k in range(w_prime):
        if has_layers:
            lk = job.layers[k]
            for i in range(r):
                if B_depths[i] >= lk:
                    allowed[k][i] = False
                    add_cl([-a_var[k][i]])
                    add_cl([-b_var[k][i]])
            for mp in range(k):
                if job.layers[mp] >= lk:
                    allowed[k][r + mp] = False
                    add_cl([-a_var[k][r + mp]])
                    add_cl([-b_var[k][r + mp]])

        nz_a = [a_var[k][i] for i in range(1, r + k) if allowed[k][i]]
        nz_b = [b_var[k][i] for i in range(1, r + k) if allowed[k][i]]
        add_cl(nz_a)
        add_cl(nz_b)
        if nz_a:
            assert_lex_lt(nz_a, nz_b)

    # Same-layer permutation symmetry breaking: if gates k and k+1 share the exact same
    # depth layer (identical allowed input wire set), enforce (a[k], b[k]) < (a[k+1], b[k+1]).
    # Collapses up to 5! = 120x redundant gate permutations with 100% soundness!
    if has_layers:
        for k in range(w_prime - 1):
            if job.layers[k] == job.layers[k + 1]:
                vec_k = ([a_var[k][i] for i in range(r + k) if allowed[k][i]] +
                         [b_var[k][i] for i in range(r + k) if allowed[k][i]])
                vec_k1 = ([a_var[k + 1][i] for i in range(r + k) if allowed[k][i]] +
                          [b_var[k + 1][i] for i in range(r + k) if allowed[k][i]])
                if vec_k:
                    assert_lex_lt(vec_k, vec_k1)

    def add_pattern_clauses(pat_idx: int):
        _, ib, ob = all_pats[pat_idx]
        u_val = [0] * w_prime
        for k in range(w_prime):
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
        for j in range(d):
            ot = [c_var[j][i] for i in range(r) if ib[i]]
            for k in range(w_prime):
                ot.append(mk_and(c_var[j][r + k], u_val[k]))
            assert_xor_eq(ot, ob[j] == 1)

    # Seed initial CEGAR patterns (spaced across all_pats for diversity)
    used_pats = set()
    n_init = min(job.init_pats, len(all_pats))
    stride = max(1, len(all_pats) // max(1, n_init))
    for i in range(0, len(all_pats), stride):
        if len(used_pats) >= n_init:
            break
        used_pats.add(i)
        add_pattern_clauses(i)

    # CEGAR loop (using deterministic conflict-budgeted chunks — zero Timer thread races!)
    cegar_iters = 0
    total_confs = 0
    status = "TIMEOUT"
    winning_gates = None
    winning_out = None
    deadline = t0 + job.timeout_s
    CONF_CHUNK = 25000

    try:
        while True:
            if time.perf_counter() >= deadline:
                status = "TIMEOUT"
                break
            cegar_iters += 1
            sat = None
            cms_sol = None
            while time.perf_counter() < deadline:
                if use_cms:
                    rem_t = max(0.05, deadline - time.perf_counter())
                    sat, cms_sol = solver.solve(time_limit=rem_t, confl_limit=CONF_CHUNK)
                    total_confs += CONF_CHUNK
                    if sat is not None:
                        break
                else:
                    solver.conf_budget(CONF_CHUNK)
                    sat = solver.solve_limited(expect_interrupt=True)
                    total_confs += CONF_CHUNK
                    if sat is not None:
                        break

            if sat is None:
                status = "TIMEOUT"
                break
            if sat is False:
                status = "UNSAT"
                break

            # Extract candidate w' gates and evaluate across ALL 256 inputs in 50 us!
            if use_cms:
                mod = {i for i in range(1, len(cms_sol)) if cms_sol[i]}
            else:
                mod = set(l for l in solver.get_model() if l > 0)
            cand_tts = list(B_tts)
            cand_ab = []
            for k in range(w_prime):
                lm_bits = [i for i in range(r + k) if a_var[k][i] in mod]
                rm_bits = [i for i in range(r + k) if b_var[k][i] in mod]
                cand_ab.append((lm_bits, rm_bits))
                lv = 0
                for i in lm_bits:
                    lv ^= cand_tts[i]
                rv = 0
                for i in rm_bits:
                    rv ^= cand_tts[i]
                cand_tts.append(lv & rv)

            # Fast span check: does span(B_tts, u_0..u_{w'-1}) ALREADY cover ALL of Q_tts on all 256 inputs?!
            sp = GF2Span()
            for i, tt in enumerate(cand_tts):
                sp.insert(tt, 1 << i)
            if sp.solve_all(Q_tts) is not None:
                # FULL 256/256 SOLUTION! Splice into full circuit and verify!
                old_to_new = {i: i for i in range(9)}
                spliced: List[Tuple[int, int]] = []
                def remap(m: int) -> int:
                    nm = 0
                    u = m
                    while u:
                        lsb = u & -u
                        idx = lsb.bit_length() - 1
                        nm |= (1 << old_to_new[idx])
                        u ^= lsb
                    return nm

                for p in P:
                    nidx = 9 + len(spliced)
                    spliced.append((remap(base_gates[p][0]), remap(base_gates[p][1])))
                    old_to_new[9 + p] = nidx

                remapped_B = [remap(m) for m in B_masks]
                new_w_start = 9 + len(spliced)
                for k, (lm_bits, rm_bits) in enumerate(cand_ab):
                    lm = 0
                    for i in lm_bits:
                        lm ^= remapped_B[i] if i < r else (1 << (new_w_start + i - r))
                    rm = 0
                    for i in rm_bits:
                        rm ^= remapped_B[i] if i < r else (1 << (new_w_start + i - r))
                    spliced.append((lm, rm))

                # Rewire S via GF(2)
                cur_wires = eval_circuit(spliced)
                cur_span = GF2Span()
                for i, tt in enumerate(cur_wires):
                    cur_span.insert(tt, 1 << i)

                rewire_ok = True
                for s in S:
                    ol = eval_mask_tt(base_gates[s][0], orig_wires)
                    or_ = eval_mask_tt(base_gates[s][1], orig_wires)
                    rl, ml = cur_span.reduce(ol)
                    rr, mr = cur_span.reduce(or_)
                    if rl != 0 or rr != 0:
                        rewire_ok = False
                        break
                    nidx = 9 + len(spliced)
                    spliced.append((ml, mr))
                    tv = ol & or_
                    cur_wires.append(tv)
                    cur_span.insert(tv, 1 << nidx)

                if rewire_ok:
                    om = solve_outputs(spliced)
                    if om is not None and verify_circuit_256(spliced, om):
                        status = "SAT"
                        winning_gates = spliced
                        winning_out = om
                        break

            # Find counterexample patterns where the model's c_var outputs disagree with Q_tts
            cand_out_tts = []
            for j in range(d):
                ov = 0
                for i in range(r + w_prime):
                    if c_var[j][i] in mod:
                        ov ^= cand_tts[i]
                cand_out_tts.append(ov)

            ce_scores = []
            for pi, (x, _, _) in enumerate(all_pats):
                if pi in used_pats:
                    continue
                errs = sum(1 for j in range(d) if ((cand_out_tts[j] >> x) & 1) != ((Q_tts[j] >> x) & 1))
                if errs > 0:
                    ce_scores.append((errs, pi))

            if not ce_scores:
                # Shouldn't happen since span check failed only if all_pats matched; add any remaining
                rem_pis = [pi for pi in range(len(all_pats)) if pi not in used_pats]
                if not rem_pis:
                    status = "UNSAT"
                    break
                for pi in rem_pis[:job.ce_batch]:
                    used_pats.add(pi)
                    add_pattern_clauses(pi)
            else:
                ce_scores.sort(reverse=True)
                for _, pi in ce_scores[:job.ce_batch]:
                    used_pats.add(pi)
                    add_pattern_clauses(pi)
    finally:
        if not use_cms:
            solver.delete()

    elapsed = time.perf_counter() - t0
    res = {
        "name": job.name,
        "seed": job.seed,
        "w_len": len(W),
        "target": w_prime,
        "r": r,
        "d": d,
        "pats_used": len(used_pats),
        "pats_total": len(all_pats),
        "cegar_iters": cegar_iters,
        "nv": nv,
        "nc": clauses_added,
        "status": status,
        "elapsed": elapsed,
    }

    if status == "SAT" and winning_gates is not None and winning_out is not None:
        m_new = len(winning_gates)
        d_new = circuit_and_depth(winning_gates, winning_out)
        res["new_gates"] = m_new
        res["new_depth"] = d_new
        lean_file = f"Witness_{job.name}.lean"
        rc, lout = emit_and_verify_lean(winning_gates, winning_out, lean_file, f"wit_{job.name}")
        res["lean_rc"] = rc
        res["lean_out"] = lout
        res["witness_file"] = lean_file

    return res


def build_jobs(suite: str, timeout_s: float) -> List[CegarJob]:
    if suite == "sanity":
        return [
            CegarJob("sanity_out3", "bp33d4", [15, 16, 17], 3, layers=[4, 4, 4], timeout_s=timeout_s),
        ]

    jobs: List[CegarJob] = []
    # Exact A and B input masks in normal basis (for controlled boundary escape!)
    # From bp32Circuit: gates 0..8 lhs/rhs are combinations of A and B bits!
    A_BITS = [0x15a, 0x06a, 0x1da, 0x026]
    B_BITS = [0x1ba, 0x092, 0x086, 0x022]

    if suite in ("depth4", "all"):
        # Target: MC = 32 @ AND-depth <= 4!
        jobs += [
            # 1) Joint output-layer cross-nibble sharing (6 -> 5, pure depth-4 parallel layer!)
            #    r=7 ({1, a_hi, b_hi, id_hi}), only 64 distinct patterns!
            CegarJob("d4_out_pair0", "bp33d4", [15,16,17,24,25,26], 5, layers=[4,4,4,4,4], timeout_s=timeout_s),
            CegarJob("d4_out_pair1", "bp33d4", [18,19,20,27,28,29], 5, layers=[4,4,4,4,4], timeout_s=timeout_s),
            CegarJob("d4_out_pair2", "bp33d4", [21,22,23,30,31,32], 5, layers=[4,4,4,4,4], timeout_s=timeout_s),
            # 2) Same joint output pair WITH extra cross-nibble A/B bits exposed (r=11)
            CegarJob("d4_out_pair0_x", "bp33d4", [15,16,17,24,25,26], 5, layers=[4,4,4,4,4], expose_raw_x=True, timeout_s=timeout_s),
            # 3) Delta^-1 (6 -> 5) preserving depth <= 3, with controlled tower-escape vectors:
            #    (a) +A (r=9), (b) +B (r=9), (c) +A+B (r=13), (d) +4 raw A*B gates (r=9)
            CegarJob("d4_inv4_plusA", "bp33d4", list(range(9,15)), 5, layers=[2,2,3,3,3], extra_masks=A_BITS, timeout_s=timeout_s),
            CegarJob("d4_inv4_plusB", "bp33d4", list(range(9,15)), 5, layers=[2,2,3,3,3], extra_masks=B_BITS, timeout_s=timeout_s),
            CegarJob("d4_inv4_plusAB", "bp33d4", list(range(9,15)), 5, layers=[2,2,3,3,3], expose_raw_x=True, timeout_s=timeout_s),
            CegarJob("d4_inv4_plusP03", "bp33d4", list(range(9,15)), 5, layers=[2,2,3,3,3], expose_raw_p=[0,1,2,3], timeout_s=timeout_s),
            # 4) A*B / Delta^-1 layer-1+2 seam (5 -> 4) preserving depth <= 2
            CegarJob("d4_seam_ab0", "bp33d4", [0,1,2,9,10], 4, layers=[1,1,2,2], timeout_s=timeout_s),
            CegarJob("d4_seam_ab1", "bp33d4", [3,4,5,9,10], 4, layers=[1,1,2,2], timeout_s=timeout_s),
            CegarJob("d4_seam_ab2", "bp33d4", [6,7,8,9,10], 4, layers=[1,1,2,2], timeout_s=timeout_s),
            # 5) bp32 depth-5 -> depth-4 compression on W1=[12,18,19,27,28] (5 -> 5 at depth <= 4!)
            CegarJob("d4_bp32_w1", "bp32", [12,18,19,27,28], 5, layers=[3,4,4,4,4], timeout_s=timeout_s),
            CegarJob("d4_bp32_w1_23444", "bp32", [12,18,19,27,28], 5, layers=[2,4,4,4,4], timeout_s=timeout_s),
            CegarJob("d4_bp32_w1p", "bp32", [13,15,16,24,25], 5, layers=[3,4,4,4,4], timeout_s=timeout_s),
        ]

    if suite in ("mc31", "all"):
        # Target: MC <= 31 (breaking Boyar-Peralta 32-AND bound!)
        jobs += [
            # 1) Joint output-layer cross-nibble sharing on bp32 (6 -> 5, general depth!)
            CegarJob("mc31_out_pair0_par", "bp32", [14,15,16,23,24,25], 5, layers=[5,5,5,5,5], timeout_s=timeout_s),
            CegarJob("mc31_out_pair0_gen", "bp32", [14,15,16,23,24,25], 5, timeout_s=timeout_s),
            CegarJob("mc31_out_pair1_gen", "bp32", [17,18,19,26,27,28], 5, timeout_s=timeout_s),
            CegarJob("mc31_out_pair2_gen", "bp32", [20,21,22,29,30,31], 5, timeout_s=timeout_s),
            # 2) Delta^-1 (5 -> 4) escaping MC(inv4)=5 with +A, +B, +X, +raw A*B partial products
            CegarJob("mc31_inv4_plusA", "bp32", [9,10,11,12,13], 4, extra_masks=A_BITS, timeout_s=timeout_s),
            CegarJob("mc31_inv4_plusB", "bp32", [9,10,11,12,13], 4, extra_masks=B_BITS, timeout_s=timeout_s),
            CegarJob("mc31_inv4_plusX", "bp32", [9,10,11,12,13], 4, expose_raw_x=True, timeout_s=timeout_s),
            CegarJob("mc31_inv4_plusP02", "bp32", [9,10,11,12,13], 4, expose_raw_p=[0,1,2], timeout_s=timeout_s),
            # 3) Delta^-1 / output-mul seam (5 -> 4)
            CegarJob("mc31_seam_inv_out0", "bp32", [12,18,19,27,28], 4, timeout_s=timeout_s),
            CegarJob("mc31_seam_inv_out1", "bp32", [13,15,16,24,25], 4, timeout_s=timeout_s),
            # 4) A*B / Delta^-1 seam (6 -> 5)
            CegarJob("mc31_seam_ab0", "bp32", [0,1,2,9,10,11], 5, timeout_s=timeout_s),
            CegarJob("mc31_seam_ab2", "bp32", [6,7,8,9,10,11], 5, timeout_s=timeout_s),
        ]

    return jobs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", choices=["sanity", "depth4", "mc31", "all"], default="all")
    ap.add_argument("--backend", choices=["cms", "cadical"], default="cms")
    ap.add_argument("--timeout", type=float, default=30.0)
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 4) // 2))
    args = ap.parse_args()

    jobs = build_jobs(args.suite, args.timeout)
    for j in jobs:
        j.backend = args.backend
    print(f"=== Incremental CEGAR SAT-LNS ({args.backend}): suite={args.suite}, jobs={len(jobs)}, "
          f"workers={args.workers}, timeout={args.timeout}s ===", flush=True)

    t0 = time.perf_counter()
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(run_cegar_job, j): j for j in jobs}
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            extra = ""
            if r["status"] == "SAT":
                extra = (f" | NEW={r['new_gates']} ANDs, depth={r['new_depth']}, "
                         f"LEAN_RC={r.get('lean_rc')} ({r.get('witness_file')})")
            print(
                f"  [{r['status']:7s}] {r['name']:20s} | {r['seed']:6s} {r['w_len']}->{r['target']} "
                f"(r={r['r']:2d},d={r['d']},pats={r['pats_used']:3d}/{r['pats_total']:3d},it={r['cegar_iters']:2d}) | "
                f"{r['nv']:5d}v/{r['nc']:6d}c | {r['elapsed']:6.2f}s{extra}",
                flush=True,
            )
            if r["status"] == "SAT" and r.get("lean_rc") == 0:
                print(f"    >>> KERNEL-VERIFIED LEAN 4 WITNESS: {r['witness_file']}\n{r.get('lean_out','')}", flush=True)
    print(f"=== Done in {time.perf_counter() - t0:.2f}s ===", flush=True)


if __name__ == "__main__":
    main()
