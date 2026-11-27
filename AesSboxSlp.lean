import AesSboxMc

/-!
# AesSboxSlp: Kernel-Verified Reflection Spec for Explicit `{AND, XOR, XNOR}` AES [Inv]S-Box SLPs

Zero external dependencies (pure Lean 4 core, importing `AesSboxMc`).
Minimal TCB: every verification theorem uses kernel-only reduction (`decide +kernel`,
NEVER `native_decide`), zero `sorry`, and zero custom axioms.

This module certifies ALL FOUR NIST Circuit Complexity metrics simultaneously in the Lean 4 kernel:
- `A`  = `#AND`
- `AD` = AND-depth
- `G`  = total 2-input gates (`#AND + #XOR + #XNOR`, zero `NOT` gates)
- `GD` = total gate depth
alongside bit-exact functional equivalence with FIPS-197 on all 256 bytes (`0x00`..`0xFF`),
for both the Forward AES S-box (`aesSboxLut` / `aesSboxAlg`) and Inverse AES S-box
(`aesInvSboxLut` / `aesInvSboxAlg`).

To keep Lean 4 kernel reduction fast and low-memory on 200-gate SLPs (crucial for CI),
`evalAll256` evaluates all 256 inputs simultaneously in `BitVec 256`, and we prove once
in the kernel (`eval_eq_of_evalAll256`) that `evalAll256` agrees bit-for-bit with the
scalar evaluator `SlpCircuit.eval` on every `x : BitVec 8`.
-/

namespace AesSboxSlp

open AesSboxMc

/-! ## 1. Dual Inverse AES S-Box Specification: Algebraic `GF(2^8)` vs FIPS-197 LUT -/

/-- Inverse FIPS-197 affine transformation `y ↦ A⁻¹·(y ⊕ 0x63)` over `GF(2)^8`. -/
def aesAffineInv (y : BitVec 8) : BitVec 8 :=
  let z := y ^^^ 0x63#8
  rotl8 z 1 ^^^ rotl8 z 3 ^^^ rotl8 z 6

/-- Algebraic Inverse AES S-box: `GF(2^8)` inversion of `aesAffineInv x`. -/
def aesInvSboxAlg (x : BitVec 8) : BitVec 8 :=
  gfInv (aesAffineInv x)

/-- Explicit 256-byte FIPS-197 Inverse AES S-box lookup table (16×16 rows). -/
def aesInvSboxRows : List (List (BitVec 8)) := [
  [0x52#8, 0x09#8, 0x6a#8, 0xd5#8, 0x30#8, 0x36#8, 0xa5#8, 0x38#8, 0xbf#8, 0x40#8, 0xa3#8, 0x9e#8, 0x81#8, 0xf3#8, 0xd7#8, 0xfb#8],
  [0x7c#8, 0xe3#8, 0x39#8, 0x82#8, 0x9b#8, 0x2f#8, 0xff#8, 0x87#8, 0x34#8, 0x8e#8, 0x43#8, 0x44#8, 0xc4#8, 0xde#8, 0xe9#8, 0xcb#8],
  [0x54#8, 0x7b#8, 0x94#8, 0x32#8, 0xa6#8, 0xc2#8, 0x23#8, 0x3d#8, 0xee#8, 0x4c#8, 0x95#8, 0x0b#8, 0x42#8, 0xfa#8, 0xc3#8, 0x4e#8],
  [0x08#8, 0x2e#8, 0xa1#8, 0x66#8, 0x28#8, 0xd9#8, 0x24#8, 0xb2#8, 0x76#8, 0x5b#8, 0xa2#8, 0x49#8, 0x6d#8, 0x8b#8, 0xd1#8, 0x25#8],
  [0x72#8, 0xf8#8, 0xf6#8, 0x64#8, 0x86#8, 0x68#8, 0x98#8, 0x16#8, 0xd4#8, 0xa4#8, 0x5c#8, 0xcc#8, 0x5d#8, 0x65#8, 0xb6#8, 0x92#8],
  [0x6c#8, 0x70#8, 0x48#8, 0x50#8, 0xfd#8, 0xed#8, 0xb9#8, 0xda#8, 0x5e#8, 0x15#8, 0x46#8, 0x57#8, 0xa7#8, 0x8d#8, 0x9d#8, 0x84#8],
  [0x90#8, 0xd8#8, 0xab#8, 0x00#8, 0x8c#8, 0xbc#8, 0xd3#8, 0x0a#8, 0xf7#8, 0xe4#8, 0x58#8, 0x05#8, 0xb8#8, 0xb3#8, 0x45#8, 0x06#8],
  [0xd0#8, 0x2c#8, 0x1e#8, 0x8f#8, 0xca#8, 0x3f#8, 0x0f#8, 0x02#8, 0xc1#8, 0xaf#8, 0xbd#8, 0x03#8, 0x01#8, 0x13#8, 0x8a#8, 0x6b#8],
  [0x3a#8, 0x91#8, 0x11#8, 0x41#8, 0x4f#8, 0x67#8, 0xdc#8, 0xea#8, 0x97#8, 0xf2#8, 0xcf#8, 0xce#8, 0xf0#8, 0xb4#8, 0xe6#8, 0x73#8],
  [0x96#8, 0xac#8, 0x74#8, 0x22#8, 0xe7#8, 0xad#8, 0x35#8, 0x85#8, 0xe2#8, 0xf9#8, 0x37#8, 0xe8#8, 0x1c#8, 0x75#8, 0xdf#8, 0x6e#8],
  [0x47#8, 0xf1#8, 0x1a#8, 0x71#8, 0x1d#8, 0x29#8, 0xc5#8, 0x89#8, 0x6f#8, 0xb7#8, 0x62#8, 0x0e#8, 0xaa#8, 0x18#8, 0xbe#8, 0x1b#8],
  [0xfc#8, 0x56#8, 0x3e#8, 0x4b#8, 0xc6#8, 0xd2#8, 0x79#8, 0x20#8, 0x9a#8, 0xdb#8, 0xc0#8, 0xfe#8, 0x78#8, 0xcd#8, 0x5a#8, 0xf4#8],
  [0x1f#8, 0xdd#8, 0xa8#8, 0x33#8, 0x88#8, 0x07#8, 0xc7#8, 0x31#8, 0xb1#8, 0x12#8, 0x10#8, 0x59#8, 0x27#8, 0x80#8, 0xec#8, 0x5f#8],
  [0x60#8, 0x51#8, 0x7f#8, 0xa9#8, 0x19#8, 0xb5#8, 0x4a#8, 0x0d#8, 0x2d#8, 0xe5#8, 0x7a#8, 0x9f#8, 0x93#8, 0xc9#8, 0x9c#8, 0xef#8],
  [0xa0#8, 0xe0#8, 0x3b#8, 0x4d#8, 0xae#8, 0x2a#8, 0xf5#8, 0xb0#8, 0xc8#8, 0xeb#8, 0xbb#8, 0x3c#8, 0x83#8, 0x53#8, 0x99#8, 0x61#8],
  [0x17#8, 0x2b#8, 0x04#8, 0x7e#8, 0xba#8, 0x77#8, 0xd6#8, 0x26#8, 0xe1#8, 0x69#8, 0x14#8, 0x63#8, 0x55#8, 0x21#8, 0x0c#8, 0x7d#8]
]

private def getD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: as, n + 1 => getD d as n

def aesInvSboxLut (x : BitVec 8) : BitVec 8 :=
  let n := x.toNat
  let row := getD [] aesInvSboxRows (n / 16)
  getD 0x00#8 row (n % 16)

theorem aesInvSbox_alg_eq_lut : ∀ x : BitVec 8, aesInvSboxAlg x = aesInvSboxLut x := by
  decide +kernel

theorem aesInvSbox_left_inv : ∀ x : BitVec 8, aesSboxAlg (aesInvSboxAlg x) = x := by
  decide +kernel

theorem aesInvSbox_right_inv : ∀ x : BitVec 8, aesInvSboxAlg (aesSboxAlg x) = x := by
  decide +kernel

/-! ## 2. Explicit `{AND, XOR, XNOR}` Straight-Line Program Model -/

/-- Two-input Boolean gate primitives in `{AND, XOR, XNOR}` (zero `NOT` gates). -/
inductive GateOp where
  | xor
  | xnor
  | and
  deriving Repr, DecidableEq

/-- One 2-input gate in a straight-line program (SLP).
    Wire indices `0..7` denote the 8 inputs (MSB-first, matching NIST NCFF-0.1-2026);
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

/-- Lookup wire `w` in a reverse-ordered wire list `[v_{n-1}, ..., v_0]` of length `n`. -/
private def getRev {α : Type} (d : α) (ws : List α) (n w : Nat) : α :=
  getD d ws (n - 1 - w)

/-- Evaluate one gate primitive on scalar `Bool`s. -/
private def evalOp : GateOp → Bool → Bool → Bool
  | .xor,  a, b => xor a b
  | .xnor, a, b => !(xor a b)
  | .and,  a, b => a && b

/-- Structurally recursive scalar evaluation over reverse-ordered wire list `[w_{n-1}, ..., w_0]`. -/
private def evalGatesRev : List SlpGate → List Bool → Nat → List Bool
  | [], ws, _ => ws
  | g :: gs, ws, n =>
    let a := getRev false ws n g.in1
    let b := getRev false ws n g.in2
    evalGatesRev gs (evalOp g.op a b :: ws) (n + 1)

/-- Pack 8 output wires (MSB-first matching NIST NCFF-0.1-2026) into `BitVec 8`. -/
private def packOutsMsb (ws : List Bool) (n : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | w :: rest, acc =>
    let bit := if getRev false ws n w then 1 else 0
    packOutsMsb ws n rest (acc * 2 + bit)

/-- Total scalar evaluator for an explicit `{AND, XOR, XNOR}` SLP circuit on a byte `x : BitVec 8`
    (inputs MSB-first: wire 0 = bit 7, ..., wire 7 = bit 0; outputs MSB-first). -/
def SlpCircuit.eval (c : SlpCircuit) (x : BitVec 8) : BitVec 8 :=
  let initRev : List Bool :=
    [ x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 3,
      x.getLsbD 4, x.getLsbD 5, x.getLsbD 6, x.getLsbD 7 ]
  let finalRev := evalGatesRev c.gates initRev 8
  let totalN := 8 + c.gates.length
  BitVec.ofNat 8 (packOutsMsb finalRev totalN c.outs 0)

/-! ## 3. Bit-Parallel `BitVec 256` Kernel Evaluator & Verified Reflection Theorem -/

private def allOnes256 : BitVec 256 :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF#256

private def evalOp256 : GateOp → BitVec 256 → BitVec 256 → BitVec 256
  | .xor,  a, b => a ^^^ b
  | .xnor, a, b => (a ^^^ b) ^^^ allOnes256
  | .and,  a, b => a &&& b

private def evalGatesRev256 : List SlpGate → List (BitVec 256) → Nat → List (BitVec 256)
  | [], ws, _ => ws
  | g :: gs, ws, n =>
    let a := getRev (0#256) ws n g.in1
    let b := getRev (0#256) ws n g.in2
    evalGatesRev256 gs (evalOp256 g.op a b :: ws) (n + 1)

private def initInputs256Rev : List (BitVec 256) := [
  0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA#256,
  0xCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC#256,
  0xF0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0#256,
  0xFF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00#256,
  0xFFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000#256,
  0xFFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000#256,
  0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF0000000000000000#256,
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000#256
]

/-- Evaluate an SLP across all 256 bytes simultaneously in `BitVec 256`, returning the 8 MSB-first
    256-bit output truth-table vectors. -/
def SlpCircuit.evalAll256 (c : SlpCircuit) : List (BitVec 256) :=
  let finalRev := evalGatesRev256 c.gates initInputs256Rev 8
  let totalN := 8 + c.gates.length
  c.outs.map (fun w => getRev (0#256) finalRev totalN w)

private def packVecsMsb (i : Nat) : List (BitVec 256) → Nat → Nat
  | [], acc => acc
  | v :: vs, acc =>
    let bit := if v.getLsbD i then 1 else 0
    packVecsMsb i vs (acc * 2 + bit)

private def buildTargetBit256 (f : BitVec 8 → BitVec 8) (bitIdx : Nat) : BitVec 256 :=
  let rec loop : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      let b := if (f (BitVec.ofNat 8 k)).getLsbD bitIdx then 1 else 0
      loop k (acc * 2 + b)
  BitVec.ofNat 256 (loop 256 0)

def aesSboxTarget256 : List (BitVec 256) :=
  [ buildTargetBit256 aesSboxLut 7, buildTargetBit256 aesSboxLut 6,
    buildTargetBit256 aesSboxLut 5, buildTargetBit256 aesSboxLut 4,
    buildTargetBit256 aesSboxLut 3, buildTargetBit256 aesSboxLut 2,
    buildTargetBit256 aesSboxLut 1, buildTargetBit256 aesSboxLut 0 ]

def aesInvSboxTarget256 : List (BitVec 256) :=
  [ buildTargetBit256 aesInvSboxLut 7, buildTargetBit256 aesInvSboxLut 6,
    buildTargetBit256 aesInvSboxLut 5, buildTargetBit256 aesInvSboxLut 4,
    buildTargetBit256 aesInvSboxLut 3, buildTargetBit256 aesInvSboxLut 2,
    buildTargetBit256 aesInvSboxLut 1, buildTargetBit256 aesInvSboxLut 0 ]

private theorem getLsbD_allOnes256 : ∀ i : Fin 256, allOnes256.getLsbD i.val = true := by
  decide +kernel

private theorem getLsbD_evalOp256 (op : GateOp) (a b : BitVec 256) {i : Nat} (hi : i < 256) :
    (evalOp256 op a b).getLsbD i = evalOp op (a.getLsbD i) (b.getLsbD i) := by
  cases op with
  | xor => exact BitVec.getLsbD_xor
  | and => exact BitVec.getLsbD_and
  | xnor =>
    change ((a ^^^ b) ^^^ allOnes256).getLsbD i = !(xor (a.getLsbD i) (b.getLsbD i))
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, getLsbD_allOnes256 ⟨i, hi⟩]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem getD_map_getLsbD (ws : List (BitVec 256)) (i k : Nat) :
    getD false (ws.map (fun v => v.getLsbD i)) k = (getD (0#256) ws k).getLsbD i := by
  induction ws generalizing k with
  | nil => simp [getD]
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem evalGatesRev_map_getLsbD (gs : List SlpGate) (ws : List (BitVec 256)) (n : Nat)
    {i : Nat} (hi : i < 256) :
    evalGatesRev gs (ws.map (fun v => v.getLsbD i)) n =
      (evalGatesRev256 gs ws n).map (fun v => v.getLsbD i) := by
  induction gs generalizing ws n with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGatesRev, evalGatesRev256, getRev]
    rw [getD_map_getLsbD, getD_map_getLsbD, ← getLsbD_evalOp256 g.op _ _ hi]
    exact ih (evalOp256 g.op (getD 0#256 ws (n - 1 - g.in1)) (getD 0#256 ws (n - 1 - g.in2)) :: ws) (n + 1)

private theorem packOutsMsb_eq_packVecsMsb (ws : List (BitVec 256)) (n i : Nat)
    (outs : List Nat) (acc : Nat) :
    packOutsMsb (ws.map (fun v => v.getLsbD i)) n outs acc =
      packVecsMsb i (outs.map (fun w => getRev (0#256) ws n w)) acc := by
  induction outs generalizing acc with
  | nil => rfl
  | cons w rest ih =>
    simp only [packOutsMsb, packVecsMsb, List.map, getRev, getD_map_getLsbD]
    exact ih _

private theorem initInputs256Rev_spec :
    ∀ x : BitVec 8,
      initInputs256Rev.map (fun v => v.getLsbD x.toNat) =
        [ x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 3,
          x.getLsbD 4, x.getLsbD 5, x.getLsbD 6, x.getLsbD 7 ] := by
  decide +kernel

private theorem aesSboxTarget256_spec :
    ∀ x : BitVec 8, BitVec.ofNat 8 (packVecsMsb x.toNat aesSboxTarget256 0) = aesSboxLut x := by
  decide +kernel

private theorem aesInvSboxTarget256_spec :
    ∀ x : BitVec 8, BitVec.ofNat 8 (packVecsMsb x.toNat aesInvSboxTarget256 0) = aesInvSboxLut x := by
  decide +kernel

/-- Soundness of bit-parallel `evalAll256` with respect to scalar `SlpCircuit.eval`. -/
theorem eval_eq_packVecsMsb (c : SlpCircuit) (x : BitVec 8) :
    c.eval x = BitVec.ofNat 8 (packVecsMsb x.toNat c.evalAll256 0) := by
  dsimp only [SlpCircuit.eval, SlpCircuit.evalAll256]
  rw [← initInputs256Rev_spec x]
  rw [evalGatesRev_map_getLsbD c.gates initInputs256Rev 8 x.isLt]
  rw [packOutsMsb_eq_packVecsMsb]

theorem eval_eq_aesSboxLut_of_evalAll256 (c : SlpCircuit)
    (h : c.evalAll256 = aesSboxTarget256) :
    ∀ x : BitVec 8, c.eval x = aesSboxLut x := by
  intro x
  rw [eval_eq_packVecsMsb, h]
  exact aesSboxTarget256_spec x

theorem eval_eq_aesInvSboxLut_of_evalAll256 (c : SlpCircuit)
    (h : c.evalAll256 = aesInvSboxTarget256) :
    ∀ x : BitVec 8, c.eval x = aesInvSboxLut x := by
  intro x
  rw [eval_eq_packVecsMsb, h]
  exact aesInvSboxTarget256_spec x

/-! ## 4. Causality, Gate Tallies, Depth Metrics, and Certification Predicates -/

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

/-- Exact multi-metric certification predicate for a Forward AES S-box SLP. -/
def IsAesSboxSlp (c : SlpCircuit) (maxA maxAD maxG maxGD : Nat) : Prop :=
  c.isCausal = true ∧
  c.andCount ≤ maxA ∧
  c.andDepth ≤ maxAD ∧
  c.gateCount ≤ maxG ∧
  c.gateDepth ≤ maxGD ∧
  (∀ x : BitVec 8, c.eval x = aesSboxLut x)

/-- Exact multi-metric certification predicate for an Inverse AES S-box SLP. -/
def IsAesInvSboxSlp (c : SlpCircuit) (maxA maxAD maxG maxGD : Nat) : Prop :=
  c.isCausal = true ∧
  c.andCount ≤ maxA ∧
  c.andDepth ≤ maxAD ∧
  c.gateCount ≤ maxG ∧
  c.gateDepth ≤ maxGD ∧
  (∀ x : BitVec 8, c.eval x = aesInvSboxLut x)

theorem IsAesSboxSlp.eq_alg {c : SlpCircuit} {maxA maxAD maxG maxGD : Nat}
    (h : IsAesSboxSlp c maxA maxAD maxG maxGD) :
    ∀ x : BitVec 8, c.eval x = aesSboxAlg x := by
  intro x
  rw [aesSbox_alg_eq_lut]
  exact h.2.2.2.2.2 x

theorem IsAesInvSboxSlp.eq_alg {c : SlpCircuit} {maxA maxAD maxG maxGD : Nat}
    (h : IsAesInvSboxSlp c maxA maxAD maxG maxGD) :
    ∀ x : BitVec 8, c.eval x = aesInvSboxAlg x := by
  intro x
  rw [aesInvSbox_alg_eq_lut]
  exact h.2.2.2.2.2 x

#print axioms aesInvSbox_alg_eq_lut
#print axioms aesInvSbox_left_inv
#print axioms eval_eq_aesSboxLut_of_evalAll256
#print axioms eval_eq_aesInvSboxLut_of_evalAll256

end AesSboxSlp
