import AesSboxMc

/-!
# AesSboxSlp: Kernel-Verified Reflection Spec for Explicit `{AND, XOR, XNOR}` AES S-Box SLPs

Zero external dependencies (pure Lean 4 core, importing `AesSboxMc`).
Minimal TCB: every verification theorem uses kernel-only reduction (`decide +kernel`,
NEVER `native_decide`), zero `sorry`, and zero custom axioms.

This module certifies ALL FOUR NIST Circuit Complexity metrics simultaneously in the Lean 4 kernel:
- `A`  = `#AND`
- `AD` = AND-depth
- `G`  = total 2-input gates (`#AND + #XOR + #XNOR`, zero `NOT` gates)
- `GD` = total gate depth
alongside bit-exact functional equivalence with FIPS-197 on all 256 bytes (`0x00`..`0xFF`).
-/

namespace AesSboxSlp

open AesSboxMc

/-- Two-input Boolean gate primitives in `{AND, XOR, XNOR}` (zero `NOT` gates). -/
inductive GateOp where
  | xor
  | xnor
  | and
  deriving Repr, DecidableEq

/-- One 2-input gate in a straight-line program (SLP).
    Wire indices `0..7` denote the 8 inputs `U0..U7` (MSB-first, matching NIST NCFF-0.1-2026);
    wire index `8 + k` denotes the output of gate `k`. -/
structure SlpGate where
  op  : GateOp
  in1 : Nat
  in2 : Nat
  deriving Repr, DecidableEq

/-- Explicit `{AND, XOR, XNOR}` straight-line program with 8 inputs and 8 outputs. -/
structure SlpCircuit where
  gates : List SlpGate
  outs  : List Nat
  deriving Repr, DecidableEq

private def getD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: as, n + 1 => getD d as n

/-- Lookup wire `w` in a reverse-ordered wire list `[v_{n-1}, ..., v_0]` of length `n`. -/
private def getRev {α : Type} (d : α) (ws : List α) (n w : Nat) : α :=
  getD d ws (n - 1 - w)

/-- Evaluate one gate primitive. -/
private def evalOp : GateOp → Bool → Bool → Bool
  | .xor,  a, b => xor a b
  | .xnor, a, b => !(xor a b)
  | .and,  a, b => a && b

/-- Structurally recursive evaluation over reverse-ordered wire values `[w_{n-1}, ..., w_0]`. -/
private def evalGatesRev : List SlpGate → List Bool → Nat → List Bool
  | [], ws, _ => ws
  | g :: gs, ws, n =>
    let a := getRev false ws n g.in1
    let b := getRev false ws n g.in2
    evalGatesRev gs (evalOp g.op a b :: ws) (n + 1)

/-- Pack 8 output wires (`S0..S7`, MSB-first matching NIST NCFF-0.1-2026) into `BitVec 8`. -/
private def packOutsMsb (ws : List Bool) (n : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | w :: rest, acc =>
    let bit := if getRev false ws n w then 1 else 0
    packOutsMsb ws n rest (acc * 2 + bit)

/-- Total evaluator for an explicit `{AND, XOR, XNOR}` SLP circuit on a byte `x : BitVec 8`
    (inputs `U0..U7` MSB-first: `U0 = bit 7`, ..., `U7 = bit 0`; outputs `S0..S7` MSB-first). -/
def SlpCircuit.eval (c : SlpCircuit) (x : BitVec 8) : BitVec 8 :=
  let initRev : List Bool :=
    [ x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 3,
      x.getLsbD 4, x.getLsbD 5, x.getLsbD 6, x.getLsbD 7 ]
  let finalRev := evalGatesRev c.gates initRev 8
  let totalN := 8 + c.gates.length
  BitVec.ofNat 8 (packOutsMsb finalRev totalN c.outs 0)

/-- Causality & well-formedness check: every gate `k` reads only wires `< 8 + k`,
    there are exactly 8 outputs, and every output wire is `< 8 + gates.length`. -/
private def checkCausalGates : List SlpGate → Nat → Bool
  | [], _ => true
  | g :: gs, n => g.in1 < n && g.in2 < n && checkCausalGates gs (n + 1)

private def checkOutsInBounds (totalN : Nat) : List Nat → Bool
  | [] => true
  | w :: ws => w < totalN && checkOutsInBounds totalN ws

def SlpCircuit.isCausal (c : SlpCircuit) : Bool :=
  let totalN := 8 + c.gates.length
  c.outs.length == 8 && checkCausalGates c.gates 8 && checkOutsInBounds totalN c.outs

/-- Exact gate tallies (zero `NOT` gates by construction of `GateOp`). -/
def SlpCircuit.gateCount (c : SlpCircuit) : Nat := c.gates.length

def SlpCircuit.andCount (c : SlpCircuit) : Nat :=
  c.gates.foldl (fun acc g => if g.op == .and then acc + 1 else acc) 0

def SlpCircuit.xorCount (c : SlpCircuit) : Nat :=
  c.gates.foldl (fun acc g => if g.op == .xor then acc + 1 else acc) 0

def SlpCircuit.xnorCount (c : SlpCircuit) : Nat :=
  c.gates.foldl (fun acc g => if g.op == .xnor then acc + 1 else acc) 0

/-- Exact gate depth (`GD`) and AND-depth (`AD`) across the 8 outputs. -/
private def computeDepthsRev (andOnly : Bool) : List SlpGate → List Nat → Nat → List Nat
  | [], ds, _ => ds
  | g :: gs, ds, n =>
    let d1 := getRev 0 ds n g.in1
    let d2 := getRev 0 ds n g.in2
    let inc := if andOnly then (if g.op == .and then 1 else 0) else 1
    let d := max d1 d2 + inc
    computeDepthsRev andOnly gs (d :: ds) (n + 1)

private def maxOutDepth (ds : List Nat) (n : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | w :: ws, acc => maxOutDepth ds n ws (max acc (getRev 0 ds n w))

def SlpCircuit.gateDepth (c : SlpCircuit) : Nat :=
  let ds := computeDepthsRev false c.gates [0, 0, 0, 0, 0, 0, 0, 0] 8
  maxOutDepth ds (8 + c.gates.length) c.outs 0

def SlpCircuit.andDepth (c : SlpCircuit) : Nat :=
  let ds := computeDepthsRev true c.gates [0, 0, 0, 0, 0, 0, 0, 0] 8
  maxOutDepth ds (8 + c.gates.length) c.outs 0

/-- Exact multi-metric certification predicate for an explicit `{AND, XOR, XNOR}` AES S-box SLP. -/
def IsAesSboxSlp (c : SlpCircuit) (maxA maxAD maxG maxGD : Nat) : Prop :=
  c.isCausal = true ∧
  c.andCount ≤ maxA ∧
  c.andDepth ≤ maxAD ∧
  c.gateCount ≤ maxG ∧
  c.gateDepth ≤ maxGD ∧
  (∀ x : BitVec 8, c.eval x = aesSboxLut x)

/-- Any certified SLP matching `aesSboxLut` also matches the algebraic `GF(2^8)` specification. -/
theorem IsAesSboxSlp.eq_alg {c : SlpCircuit} {maxA maxAD maxG maxGD : Nat}
    (h : IsAesSboxSlp c maxA maxAD maxG maxGD) :
    ∀ x : BitVec 8, c.eval x = aesSboxAlg x := by
  intro x
  rw [aesSbox_alg_eq_lut]
  exact h.2.2.2.2.2 x

end AesSboxSlp
