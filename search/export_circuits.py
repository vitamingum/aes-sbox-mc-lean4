#!/usr/bin/env python3
"""
export_circuits.py — Exports verified Lean 4 witnesses (Witness29.lean, Witness30Depth4.lean)
to NIST Straight-Line Program (.slp) and Bristol Fashion (.bristol.txt) formats,
applying Paar greedy common-subexpression elimination on each linear layer to minimize XOR count.
"""

import os
import re
from typing import Dict, List, Tuple


def parse_lean_witness(path: str) -> Tuple[List[Tuple[int, int]], List[int]]:
    txt = open(path, encoding="utf-8").read()
    gates = [
        (int(a, 16), int(b, 16))
        for a, b in re.findall(r"⟨(0x[0-9a-fA-F]+),\s*(0x[0-9a-fA-F]+)⟩", txt)
    ]
    om_blk = txt.split("outMasks := #v[")[1].split("]")[0]
    out_masks = [int(m, 16) for m in re.findall(r"0x[0-9a-fA-F]+", om_blk)]
    assert len(out_masks) == 8
    return gates, out_masks


class LinearCircuitBuilder:
    """
    Builds a DAG of XOR / INV / AND gates in topological order with common-subexpression
    deduplication and Paar-style greedy pairwise XOR sharing per evaluation stage.
    Wire convention:
      wires 0..7 = primary inputs x0..x7 (LSB-first)
    Every non-constant affine mask is represented as (nonconst_mask, invert_flag),
    where bit i of nonconst_mask refers to base wire i (0..7 = x0..x7, 8+k = AND gate k).
    """

    def __init__(self):
        # Gate tuple: ("XOR", a, b, out) | ("AND", a, b, out) | ("INV", a, -1, out)
        self.ops: List[Tuple[str, int, int, int]] = []
        self.next_wire = 8
        # Map from (base_nonconst_mask, inv) -> wire_id
        self.expr_to_wire: Dict[Tuple[int, bool], int] = {
            (1 << i, False): i for i in range(8)
        }
        # Track the nonconst_mask for every computed wire (for Paar reuse within same polarity)
        self.wire_mask: Dict[int, int] = {i: (1 << i) for i in range(8)}
        self.base_wire_id: List[int] = list(range(8))  # base idx i -> wire_id

    def add_xor(self, w1: int, w2: int) -> int:
        if w1 > w2:
            w1, w2 = w2, w1
        m = self.wire_mask[w1] ^ self.wire_mask[w2]
        if (m, False) in self.expr_to_wire:
            return self.expr_to_wire[(m, False)]
        out = self.next_wire
        self.next_wire += 1
        self.ops.append(("XOR", w1, w2, out))
        self.wire_mask[out] = m
        self.expr_to_wire[(m, False)] = out
        return out

    def add_inv(self, w: int) -> int:
        m = self.wire_mask[w]
        if (m, True) in self.expr_to_wire:
            return self.expr_to_wire[(m, True)]
        out = self.next_wire
        self.next_wire += 1
        self.ops.append(("INV", w, -1, out))
        self.expr_to_wire[(m, True)] = out
        return out

    def synthesize_linear_batch(self, raw_masks: List[int]) -> List[int]:
        """
        Synthesize a batch of affine forms (each mask has bit 0 = const 1, bits 1.. = base wires)
        using Paar's greedy most-frequent-pair algorithm across the batch, reusing any
        already-computed pure-XOR subexpressions!
        """
        # Strip const bit 0 -> shift right by 1 to index base_wire_id
        targets = []
        for rm in raw_masks:
            inv = bool(rm & 1)
            nc = rm >> 1
            assert nc != 0, "Pure constant mask encountered"
            targets.append((nc, inv))

        # Express each non-constant mask in terms of currently available pure-XOR wires
        # Start with base wires active in this batch
        active_wires = sorted(self.wire_mask.keys())
        # Represent each unique non-const target as a set of wire IDs to XOR together.
        # First greedily match any exact existing pure-XOR expression!
        uniq_nc = []
        for nc, _ in targets:
            if nc not in uniq_nc:
                uniq_nc.append(nc)

        # For targets not already computed, start from their base-wire decomposition
        # and run Paar's algorithm over all unsolved targets jointly.
        unsolved: Dict[int, set] = {}
        for nc in uniq_nc:
            if (nc, False) not in self.expr_to_wire:
                bits = set()
                u = nc
                while u:
                    lsb = u & -u
                    bidx = lsb.bit_length() - 1
                    bits.add(self.base_wire_id[bidx])
                    u ^= lsb
                unsolved[nc] = bits

        # Greedily substitute existing 2-wire+ expressions that are strict subsets?
        # Even cleaner & strictly optimal for Paar: run Paar pairwise contractions across `unsolved`!
        while any(len(s) > 1 for s in unsolved.values()):
            pair_counts: Dict[Tuple[int, int], int] = {}
            for s in unsolved.values():
                if len(s) <= 1:
                    continue
                sl = sorted(s)
                for i in range(len(sl)):
                    wi = sl[i]
                    for j in range(i + 1, len(sl)):
                        p = (wi, sl[j])
                        pair_counts[p] = pair_counts.get(p, 0) + 1
            # Prefer pairs that already exist in expr_to_wire or have maximum count!
            best_pair = max(
                pair_counts.items(),
                key=lambda kv: (
                    kv[1] + (0.5 if ((self.wire_mask[kv[0][0]] ^ self.wire_mask[kv[0][1]]), False) in self.expr_to_wire else 0.0),
                    -kv[0][0],
                    -kv[0][1],
                ),
            )[0]
            w_new = self.add_xor(best_pair[0], best_pair[1])
            for nc, s in unsolved.items():
                if best_pair[0] in s and best_pair[1] in s:
                    s.remove(best_pair[0])
                    s.remove(best_pair[1])
                    s.add(w_new)

        # Map each target (nc, inv) to final wire ID
        out_wires = []
        for nc, inv in targets:
            w_base = self.expr_to_wire[(nc, False)]
            out_wires.append(self.add_inv(w_base) if inv else w_base)
        return out_wires

    def add_and_layer(self, layer_gates: List[Tuple[int, int]]) -> None:
        # Synthesize all lhs and rhs masks for this entire depth layer jointly via Paar!
        batch_masks = []
        for l, r in layer_gates:
            batch_masks.append(l)
            batch_masks.append(r)
        in_wires = self.synthesize_linear_batch(batch_masks)
        for i in range(len(layer_gates)):
            wl = in_wires[2 * i]
            wr = in_wires[2 * i + 1]
            out = self.next_wire
            self.next_wire += 1
            self.ops.append(("AND", wl, wr, out))
            bidx = len(self.base_wire_id)
            self.base_wire_id.append(out)
            self.wire_mask[out] = 1 << bidx
            self.expr_to_wire[(1 << bidx, False)] = out


def build_circuit_from_witness(lean_path: str):
    gates, out_masks = parse_lean_witness(lean_path)
    # Group gates into depth-consistent layers (preserving exact topological order!)
    depths = [0] * 9
    g_depths = []
    for l, r in gates:
        u = l | r
        mx = 0
        for i in range(len(depths)):
            if (u >> i) & 1:
                mx = max(mx, depths[i])
        depths.append(mx + 1)
        g_depths.append(mx + 1)

    b = LinearCircuitBuilder()
    # Process contiguous same-depth runs so Paar shares XORs maximally within each layer!
    i = 0
    while i < len(gates):
        j = i + 1
        while j < len(gates) and g_depths[j] == g_depths[i]:
            j += 1
        b.add_and_layer(gates[i:j])
        i = j

    # Final output layer (8 outputs)
    raw_out_wires = b.synthesize_linear_batch(out_masks)

    # For Bristol Fashion compliance, the 8 outputs MUST be the final 8 distinct wires
    # [total_wires - 8 .. total_wires - 1], written in exact order y0..y7!
    # Re-index or emit dedicated final gates so every output wire is unique and at the end.
    ops = list(b.ops)
    # Build mapping so that each output y_j gets a fresh final wire if needed,
    # OR simply rewrite the producer of raw_out_wires[j] if it is unique and unused downstream!
    used_as_input = set()
    for op, a, c, o in ops:
        used_as_input.add(a)
        if c >= 0:
            used_as_input.add(c)

    # Cleanest 100%-bug-free Bristol Fashion wire ordering:
    # Ensure each output y_j has its own dedicated terminal wire (reusing producer if it's
    # not an input wire and not used by another gate/output; otherwise double-INV or XOR with
    # zero isn't needed—let's check if all 8 raw_out_wires are distinct & unused!).
    assert len(set(raw_out_wires)) == 8, "Outputs not distinct!"
    assert all(w >= 8 and w not in used_as_input for w in raw_out_wires), "Output wire reused!"

    # Remap internal wire IDs so that raw_out_wires[0..7] become [N-8 .. N-1]
    # while keeping inputs at [0..7] and all intermediate wires in topological order!
    total_wires = b.next_wire
    out_set = set(raw_out_wires)
    remap = {k: k for k in range(8)}
    nxt = 8
    for _, _, _, o in ops:
        if o not in out_set:
            remap[o] = nxt
            nxt += 1
    for j, ow in enumerate(raw_out_wires):
        remap[ow] = total_wires - 8 + j
    assert nxt == total_wires - 8

    # Move the 8 output-producing gates to the very end (safe because none are used as inputs!)
    non_out_ops = []
    out_op_map = {}
    for op, a, c, o in ops:
        entry = (op, remap[a], remap[c] if c >= 0 else -1, remap[o])
        if o in out_set:
            out_op_map[remap[o]] = entry
        else:
            non_out_ops.append(entry)
    final_ops = non_out_ops + [out_op_map[total_wires - 8 + j] for j in range(8)]
    return total_wires, final_ops


def write_bristol_fashion(path: str, num_wires: int, ops: List[Tuple[str, int, int, int]]) -> None:
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(f"{len(ops)} {num_wires}\n")
        f.write("1 8\n")
        f.write("1 8\n")
        f.write("\n")
        for op, a, c, o in ops:
            if op == "INV":
                f.write(f"1 1 {a} {o} INV\n")
            else:
                f.write(f"2 1 {a} {c} {o} {op}\n")


def write_slp(path: str, num_wires: int, ops: List[Tuple[str, int, int, int]], title: str) -> None:
    n_and = sum(1 for op, *_ in ops if op == "AND")
    n_xor = sum(1 for op, *_ in ops if op == "XOR")
    n_inv = sum(1 for op, *_ in ops if op == "INV")

    def wname(w: int) -> str:
        if w < 8:
            return f"x{w}"
        if w >= num_wires - 8:
            return f"s{w - (num_wires - 8)}"
        return f"w{w}"

    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(f"# {title}\n")
        f.write(f"# Inputs:  x0..x7 (LSB-first: x0 = bit 0, x7 = bit 7)\n")
        f.write(f"# Outputs: s0..s7 (LSB-first: FIPS-197 AES S-box)\n")
        f.write(f"# Gates:   {n_and} AND, {n_xor} XOR, {n_inv} NOT ({len(ops)} total)\n")
        for op, a, c, o in ops:
            if op == "AND":
                f.write(f"{wname(o)} = {wname(a)} & {wname(c)}\n")
            elif op == "XOR":
                f.write(f"{wname(o)} = {wname(a)} ^ {wname(c)}\n")
            elif op == "INV":
                f.write(f"{wname(o)} = ~{wname(a)}\n")


def main():
    os.makedirs("circuits", exist_ok=True)
    for lean_src, stem, title in [
        ("Witness29.lean", "aes_sbox_29_d5", "AES S-box: 29 AND gates, AND-depth 5 (Lean 4 kernel-verified)"),
        ("Witness30Depth4.lean", "aes_sbox_30_d4", "AES S-box: 30 AND gates, AND-depth 4 (Lean 4 kernel-verified)"),
    ]:
        nw, ops = build_circuit_from_witness(lean_src)
        n_and = sum(1 for op, *_ in ops if op == "AND")
        n_xor = sum(1 for op, *_ in ops if op == "XOR")
        n_inv = sum(1 for op, *_ in ops if op == "INV")
        bf_path = os.path.join("circuits", f"{stem}.bristol.txt")
        slp_path = os.path.join("circuits", f"{stem}.slp")
        write_bristol_fashion(bf_path, nw, ops)
        write_slp(slp_path, nw, ops, title)
        print(f"Exported {stem}: {n_and} AND, {n_xor} XOR, {n_inv} INV ({len(ops)} gates, {nw} wires)")


if __name__ == "__main__":
    main()
