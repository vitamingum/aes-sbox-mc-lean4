/-!
# AesSboxMc: Kernel-Verified Reflection Spec for AES S-Box Multiplicative Complexity

Zero external dependencies (pure Lean 4 core).
Minimal TCB: every verification theorem uses kernel-only reduction (`decide +kernel` / `decide`,
NEVER `native_decide`), zero `sorry`, and zero custom axioms.
-/

namespace AesSboxMc

/-! ## 1. Universal Quantification Decidability over `BitVec 8` -/

private theorem bitvec8_eq_ofNat_toNat (x : BitVec 8) : BitVec.ofNat 8 x.toNat = x := by
  cases x with
  | ofFin f =>
    apply BitVec.eq_of_toNat_eq
    simp

/-- Depth-8 divide-and-conquer universal checker over `0 .. 255`. -/
def checkTree (p : BitVec 8 → Bool) : Nat → Nat → Bool
  | 0, base => p (BitVec.ofNat 8 base)
  | d + 1, base => checkTree p d base && checkTree p d (base + 2 ^ d)

def checkAllBytes (p : BitVec 8 → Bool) : Bool :=
  checkTree p 8 0

private theorem checkTree_true (p : BitVec 8 → Bool) :
    ∀ d base, checkTree p d base = true →
      ∀ n, base ≤ n → n < base + 2 ^ d → p (BitVec.ofNat 8 n) = true
  | 0, base, h, n, hge, hlt => by
    have : n = base := by omega
    subst this
    exact h
  | d + 1, base, h, n, hge, hlt => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hmid : n < base + 2 ^ d
    · exact checkTree_true p d base h.1 n hge hmid
    · have hge' : base + 2 ^ d ≤ n := Nat.le_of_not_lt hmid
      have hlt' : n < (base + 2 ^ d) + 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
        omega
      exact checkTree_true p d (base + 2 ^ d) h.2 n hge' hlt'

private theorem checkTree_of_forall (p : BitVec 8 → Bool)
    (h : ∀ x : BitVec 8, p x = true) : ∀ d base, checkTree p d base = true
  | 0, base => h (BitVec.ofNat 8 base)
  | d + 1, base => by
    simp only [checkTree, Bool.and_eq_true]
    exact ⟨checkTree_of_forall p h d base, checkTree_of_forall p h d (base + 2 ^ d)⟩

theorem forall_bitvec8_of_checkAllBytes {p : BitVec 8 → Bool}
    (h : checkAllBytes p = true) : ∀ x : BitVec 8, p x = true := by
  intro x
  have hx := checkTree_true p 8 0 h x.toNat (Nat.zero_le _) x.isLt
  simpa [bitvec8_eq_ofNat_toNat] using hx

instance instDecidableForallBitVec8 (P : BitVec 8 → Prop) [DecidablePred P] :
    Decidable (∀ x : BitVec 8, P x) :=
  if h : checkAllBytes (fun x => decide (P x)) = true then
    isTrue fun x => of_decide_eq_true (forall_bitvec8_of_checkAllBytes h x)
  else
    isFalse fun hall =>
      h (checkTree_of_forall (fun x => decide (P x)) (fun x => decide_eq_true (hall x)) 8 0)

/-! ## 2. Dual AES S-Box Specification: Algebraic `GF(2^8)` vs FIPS-197 LUT -/

/-- Multiplication by `x` in `GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)` (`0x11B`). -/
def xtime (a : BitVec 8) : BitVec 8 :=
  let shifted := a <<< 1
  if a.getLsbD 7 then shifted ^^^ 0x1b#8 else shifted

/-- Multiplication in AES field `GF(2^8)` mod `0x11B`. -/
def gfMul (a b : BitVec 8) : BitVec 8 :=
  let rec loop : Nat → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8
    | 0, _, _, acc => acc
    | n + 1, curA, curB, acc =>
      let acc' := if curB.getLsbD 0 then acc ^^^ curA else acc
      loop n (xtime curA) (curB >>> 1) acc'
  loop 8 a b 0x00#8

/-- Squaring in `GF(2^8)`. -/
def gfSq (a : BitVec 8) : BitVec 8 := gfMul a a

/-- Finite-field inversion `x ↦ x^254` in `GF(2^8)` (with `0 ↦ 0`),
    computed via `254 = 2 + 4 + 8 + 16 + 32 + 64 + 128`. -/
def gfInv (x : BitVec 8) : BitVec 8 :=
  let x2   := gfSq x
  let x4   := gfSq x2
  let x8   := gfSq x4
  let x16  := gfSq x8
  let x32  := gfSq x16
  let x64  := gfSq x32
  let x128 := gfSq x64
  gfMul (gfMul (gfMul x2 x4) (gfMul x8 x16)) (gfMul (gfMul x32 x64) x128)

/-- Direct byte-level rotation left by `k` bits (`k < 8`). -/
def rotl8 (x : BitVec 8) (k : Nat) : BitVec 8 :=
  (x <<< k) ||| (x >>> (8 - k))

/-- FIPS-197 affine transformation `y ↦ A·y ⊕ 0x63` over `GF(2)^8`. -/
def aesAffine (y : BitVec 8) : BitVec 8 :=
  y ^^^ rotl8 y 1 ^^^ rotl8 y 2 ^^^ rotl8 y 3 ^^^ rotl8 y 4 ^^^ 0x63#8

/-- Algebraic AES S-box: `GF(2^8)` inversion mod `0x11B` followed by FIPS-197 affine map. -/
def aesSboxAlg (x : BitVec 8) : BitVec 8 :=
  aesAffine (gfInv x)

/-- Explicit 256-byte FIPS-197 AES S-box lookup table (stored as 16×16 rows). -/
def aesSboxRows : List (List (BitVec 8)) := [
  [0x63#8, 0x7c#8, 0x77#8, 0x7b#8, 0xf2#8, 0x6b#8, 0x6f#8, 0xc5#8, 0x30#8, 0x01#8, 0x67#8, 0x2b#8, 0xfe#8, 0xd7#8, 0xab#8, 0x76#8],
  [0xca#8, 0x82#8, 0xc9#8, 0x7d#8, 0xfa#8, 0x59#8, 0x47#8, 0xf0#8, 0xad#8, 0xd4#8, 0xa2#8, 0xaf#8, 0x9c#8, 0xa4#8, 0x72#8, 0xc0#8],
  [0xb7#8, 0xfd#8, 0x93#8, 0x26#8, 0x36#8, 0x3f#8, 0xf7#8, 0xcc#8, 0x34#8, 0xa5#8, 0xe5#8, 0xf1#8, 0x71#8, 0xd8#8, 0x31#8, 0x15#8],
  [0x04#8, 0xc7#8, 0x23#8, 0xc3#8, 0x18#8, 0x96#8, 0x05#8, 0x9a#8, 0x07#8, 0x12#8, 0x80#8, 0xe2#8, 0xeb#8, 0x27#8, 0xb2#8, 0x75#8],
  [0x09#8, 0x83#8, 0x2c#8, 0x1a#8, 0x1b#8, 0x6e#8, 0x5a#8, 0xa0#8, 0x52#8, 0x3b#8, 0xd6#8, 0xb3#8, 0x29#8, 0xe3#8, 0x2f#8, 0x84#8],
  [0x53#8, 0xd1#8, 0x00#8, 0xed#8, 0x20#8, 0xfc#8, 0xb1#8, 0x5b#8, 0x6a#8, 0xcb#8, 0xbe#8, 0x39#8, 0x4a#8, 0x4c#8, 0x58#8, 0xcf#8],
  [0xd0#8, 0xef#8, 0xaa#8, 0xfb#8, 0x43#8, 0x4d#8, 0x33#8, 0x85#8, 0x45#8, 0xf9#8, 0x02#8, 0x7f#8, 0x50#8, 0x3c#8, 0x9f#8, 0xa8#8],
  [0x51#8, 0xa3#8, 0x40#8, 0x8f#8, 0x92#8, 0x9d#8, 0x38#8, 0xf5#8, 0xbc#8, 0xb6#8, 0xda#8, 0x21#8, 0x10#8, 0xff#8, 0xf3#8, 0xd2#8],
  [0xcd#8, 0x0c#8, 0x13#8, 0xec#8, 0x5f#8, 0x97#8, 0x44#8, 0x17#8, 0xc4#8, 0xa7#8, 0x7e#8, 0x3d#8, 0x64#8, 0x5d#8, 0x19#8, 0x73#8],
  [0x60#8, 0x81#8, 0x4f#8, 0xdc#8, 0x22#8, 0x2a#8, 0x90#8, 0x88#8, 0x46#8, 0xee#8, 0xb8#8, 0x14#8, 0xde#8, 0x5e#8, 0x0b#8, 0xdb#8],
  [0xe0#8, 0x32#8, 0x3a#8, 0x0a#8, 0x49#8, 0x06#8, 0x24#8, 0x5c#8, 0xc2#8, 0xd3#8, 0xac#8, 0x62#8, 0x91#8, 0x95#8, 0xe4#8, 0x79#8],
  [0xe7#8, 0xc8#8, 0x37#8, 0x6d#8, 0x8d#8, 0xd5#8, 0x4e#8, 0xa9#8, 0x6c#8, 0x56#8, 0xf4#8, 0xea#8, 0x65#8, 0x7a#8, 0xae#8, 0x08#8],
  [0xba#8, 0x78#8, 0x25#8, 0x2e#8, 0x1c#8, 0xa6#8, 0xb4#8, 0xc6#8, 0xe8#8, 0xdd#8, 0x74#8, 0x1f#8, 0x4b#8, 0xbd#8, 0x8b#8, 0x8a#8],
  [0x70#8, 0x3e#8, 0xb5#8, 0x66#8, 0x48#8, 0x03#8, 0xf6#8, 0x0e#8, 0x61#8, 0x35#8, 0x57#8, 0xb9#8, 0x86#8, 0xc1#8, 0x1d#8, 0x9e#8],
  [0xe1#8, 0xf8#8, 0x98#8, 0x11#8, 0x69#8, 0xd9#8, 0x8e#8, 0x94#8, 0x9b#8, 0x1e#8, 0x87#8, 0xe9#8, 0xce#8, 0x55#8, 0x28#8, 0xdf#8],
  [0x8c#8, 0xa1#8, 0x89#8, 0x0d#8, 0xbf#8, 0xe6#8, 0x42#8, 0x68#8, 0x41#8, 0x99#8, 0x2d#8, 0x0f#8, 0xb0#8, 0x54#8, 0xbb#8, 0x16#8]
]

/-- Structurally recursive list lookup with default. -/
private def listGetD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetD d as n

/-- Table-driven AES S-box evaluator. -/
def aesSboxLut (x : BitVec 8) : BitVec 8 :=
  let n := x.toNat
  let row := listGetD [] aesSboxRows (n / 16)
  listGetD 0x00#8 row (n % 16)

/-- Kernel verification that `gfInv` is the true multiplicative inverse in `GF(2^8)`. -/
theorem gfInv_spec :
    ∀ x : BitVec 8, (x = 0x00#8 ∧ gfInv x = 0x00#8) ∨ (x ≠ 0x00#8 ∧ gfMul x (gfInv x) = 0x01#8) := by
  decide +kernel

/-- Kernel verification that the algebraic AES S-box matches FIPS-197 on all 256 bytes. -/
theorem aesSbox_alg_eq_lut : ∀ x : BitVec 8, aesSboxAlg x = aesSboxLut x := by
  decide +kernel

/-! ## 3. Canonical XAG / `AndCircuit` Parameterization -/

/-- Bitmask selecting an affine combination over `{1, x_0..x_7, t_0..t_{m-1}}`:
    - bit 0       : constant `1`
    - bits 1..8   : input bits `x_0..x_7` (LSB-first)
    - bit `9 + k` : output wire `t_k` of the `k`-th AND gate (`0 ≤ k < m`). -/
abbrev OutMask := Nat

/-- One ordered AND gate `t_k = (⊕_{i ∈ lhs} w_i) ∧ (⊕_{i ∈ rhs} w_i)`. -/
structure Gate where
  lhs : OutMask
  rhs : OutMask
  deriving Repr, DecidableEq

/-- Canonical `m`-AND XAG circuit over 8 inputs and 8 outputs. -/
structure AndCircuit where
  gates : Array Gate
  outMasks : Vector OutMask 8
  deriving Repr, DecidableEq

/-- Structurally recursive parity over wires stored in reverse order `[w_{n-1}, ..., w_0]`,
    where `pow2 = 2^(n - 1)` and `m < 2^n`. Uses only kernel-native `Nat` ops (`<`, `-`, `/`). -/
private def evalMaskRev : List Bool → Nat → Nat → Bool → Bool
  | [], _, _, acc => acc
  | w :: ws, pow2, m, acc =>
    if m == 0 then acc
    else if m < pow2 then
      evalMaskRev ws (pow2 / 2) m acc
    else
      evalMaskRev ws (pow2 / 2) (m - pow2) (xor acc w)

/-- Evaluate an affine mask against reverse-ordered wire list of length `n` with `bound = 2^n`. -/
def evalMask (wsRev : List Bool) (bound : Nat) (mask : OutMask) : Bool :=
  evalMaskRev wsRev (bound / 2) (mask % bound) false

/-- O(1)-cons gate evaluator accumulating wires in reverse order `[w_{n-1}, ..., w_0]`. -/
private def evalGatesRev : List Gate → List Bool → Nat → List Bool × Nat
  | [], wsRev, bound => (wsRev, bound)
  | g :: gs, wsRev, bound =>
    let l := evalMask wsRev bound g.lhs
    let r := evalMask wsRev bound g.rhs
    evalGatesRev gs ((l && r) :: wsRev) (bound * 2)

/-- Total evaluator for an `AndCircuit` on an 8-bit input `x`.
    By construction, gate `k` only reads wires `0 ..< 9 + k` (strictly causal). -/
def AndCircuit.eval (c : AndCircuit) (x : BitVec 8) : BitVec 8 :=
  let n := x.toNat
  let initRev : List Bool := [
    (n / 128) % 2 == 1,
    (n / 64)  % 2 == 1,
    (n / 32)  % 2 == 1,
    (n / 16)  % 2 == 1,
    (n / 8)   % 2 == 1,
    (n / 4)   % 2 == 1,
    (n / 2)   % 2 == 1,
    n         % 2 == 1,
    true
  ]
  let (wiresRev, bound) := evalGatesRev c.gates.toList initRev 512
  let ms := c.outMasks.toArray.toList
  let b0 := evalMask wiresRev bound (listGetD 0 ms 0)
  let b1 := evalMask wiresRev bound (listGetD 0 ms 1)
  let b2 := evalMask wiresRev bound (listGetD 0 ms 2)
  let b3 := evalMask wiresRev bound (listGetD 0 ms 3)
  let b4 := evalMask wiresRev bound (listGetD 0 ms 4)
  let b5 := evalMask wiresRev bound (listGetD 0 ms 5)
  let b6 := evalMask wiresRev bound (listGetD 0 ms 6)
  let b7 := evalMask wiresRev bound (listGetD 0 ms 7)
  let v : Nat :=
    (if b0 then 1 else 0) +
    (if b1 then 2 else 0) +
    (if b2 then 4 else 0) +
    (if b3 then 8 else 0) +
    (if b4 then 16 else 0) +
    (if b5 then 32 else 0) +
    (if b6 then 64 else 0) +
    (if b7 then 128 else 0)
  BitVec.ofNat 8 v

/-- Structurally recursive max depth over reverse-ordered depth list `[d_{n-1}, ..., d_0]`. -/
private def maxMaskDepthRev : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, best => best
  | d :: ds, pow2, m, best =>
    if m == 0 then best
    else if m < pow2 then
      maxMaskDepthRev ds (pow2 / 2) m best
    else
      maxMaskDepthRev ds (pow2 / 2) (m - pow2) (max best d)

private def computeGateDepthsRev : List Gate → List Nat → Nat → List Nat × Nat
  | [], dsRev, bound => (dsRev, bound)
  | g :: gs, dsRev, bound =>
    let half := bound / 2
    let dl := maxMaskDepthRev dsRev half (g.lhs % bound) 0
    let dr := maxMaskDepthRev dsRev half (g.rhs % bound) 0
    computeGateDepthsRev gs ((max dl dr + 1) :: dsRev) (bound * 2)

/-- Exact AND-depth of an `AndCircuit` (maximum AND-depth among wires feeding the 8 outputs). -/
def AndCircuit.andDepth (c : AndCircuit) : Nat :=
  let initRev : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0]
  let (dsRev, bound) := computeGateDepthsRev c.gates.toList initRev 512
  let half := bound / 2
  c.outMasks.toArray.toList.foldl (fun best m => max best (maxMaskDepthRev dsRev half (m % bound) 0)) 0

private def checkGatesCausal : List Gate → Nat → Bool
  | [], _ => true
  | g :: gs, bound =>
    (g.lhs < bound) && (g.rhs < bound) && checkGatesCausal gs (bound * 2)

/-- Checks that every gate `k` only references wires `< 9 + k` and outputs reference `< 9 + m`. -/
def AndCircuit.isCausal (c : AndCircuit) : Bool :=
  let outBound := 2 ^ (9 + c.gates.size)
  checkGatesCausal c.gates.toList 512 &&
    c.outMasks.toArray.toList.all (fun m => m < outBound)

/-! ## 4. Exact Reflection Theorem Templates -/

/-- Witness predicate: an `AndCircuit` computes the AES S-box with at most `m` AND gates. -/
def IsAesSboxMcLe (m : Nat) (c : AndCircuit) : Prop :=
  c.gates.size ≤ m ∧ ∀ x : BitVec 8, c.eval x = aesSboxLut x

/-- Witness predicate: an `AndCircuit` computes the AES S-box with at most `m` AND gates
    and AND-depth at most `d`. -/
def IsAesSboxMcDepthLe (m d : Nat) (c : AndCircuit) : Prop :=
  c.gates.size ≤ m ∧ c.andDepth ≤ d ∧ ∀ x : BitVec 8, c.eval x = aesSboxLut x

/-- Equivalence bridge: any witness verified against `aesSboxLut` automatically certifies `aesSboxAlg`. -/
theorem witness_eq_alg {c : AndCircuit} (h : ∀ x : BitVec 8, c.eval x = aesSboxLut x) :
    ∀ x : BitVec 8, c.eval x = aesSboxAlg x := by
  intro x
  rw [h x, aesSbox_alg_eq_lut x]

/-! ## 5. Verified 32-AND Boyar–Peralta Baseline Circuit (Depth 5) -/

/-- Exact 32-AND, depth-5 Boyar–Peralta normal-basis tower-field AES S-box circuit.
    - Gates 0..8   (9 ANDs, depth 1)    : `A · B` in `GF(2^4)`
    - Gates 9..13  (5 ANDs, depth 2..4) : `Δ⁻¹` in `GF(2^4)`
    - Gates 14..22 (9 ANDs, depth 5)    : `B · Δ⁻¹` in `GF(2^4)`
    - Gates 23..31 (9 ANDs, depth 5)    : `A · Δ⁻¹` in `GF(2^4)`
    - Output matrix folds basis return + FIPS-197 affine (`⊕ 0x63`) at 0 AND cost. -/
def bp32Circuit : AndCircuit := {
  gates := #[
    -- Gates 0..8: A * B in GF(2^4) [depth 1]
    ⟨0x0000000015a, 0x000000001ba⟩,
    ⟨0x0000000006a, 0x00000000092⟩,
    ⟨0x00000000130, 0x00000000128⟩,
    ⟨0x000000001da, 0x00000000086⟩,
    ⟨0x00000000026, 0x00000000022⟩,
    ⟨0x000000001fc, 0x000000000a4⟩,
    ⟨0x00000000080, 0x0000000013c⟩,
    ⟨0x0000000004c, 0x000000000b0⟩,
    ⟨0x000000000cc, 0x0000000018c⟩,
    -- Gates 9..13: Delta^-1 in GF(2^4) [depth 2..4]
    ⟨0x0000002e1bc, 0x00000028c18⟩,
    ⟨0x0000005d0fc, 0x000000306f8⟩,
    ⟨0x00000058ae0, 0x00000033140⟩,
    ⟨0x000000c0000, 0x00000018ae0⟩,
    ⟨0x00000140000, 0x0000001d0fc⟩,
    -- Gates 14..22: B * Delta^-1 in GF(2^4) [depth 5]
    ⟨0x000000001ba, 0x0000011d0fc⟩,
    ⟨0x00000000092, 0x00000533140⟩,
    ⟨0x00000000128, 0x0000042e1bc⟩,
    ⟨0x00000000086, 0x00000098ae0⟩,
    ⟨0x00000000022, 0x000002b06f8⟩,
    ⟨0x000000000a4, 0x00000228c18⟩,
    ⟨0x0000000013c, 0x00000185a1c⟩,
    ⟨0x000000000b0, 0x000007837b8⟩,
    ⟨0x0000000018c, 0x00000606da4⟩,
    -- Gates 23..31: A * Delta^-1 in GF(2^4) [depth 5]
    ⟨0x0000000015a, 0x0000011d0fc⟩,
    ⟨0x0000000006a, 0x00000533140⟩,
    ⟨0x00000000130, 0x0000042e1bc⟩,
    ⟨0x000000001da, 0x00000098ae0⟩,
    ⟨0x00000000026, 0x000002b06f8⟩,
    ⟨0x000000001fc, 0x00000228c18⟩,
    ⟨0x00000000080, 0x00000185a1c⟩,
    ⟨0x0000000004c, 0x000007837b8⟩,
    ⟨0x000000000cc, 0x00000606da4⟩
  ],
  outMasks := #v[
    0x16b1b000001,
    0x0f30d800001,
    0x183ae800000,
    0x15d00000000,
    0x18379800000,
    0x0360d800001,
    0x146a3000001,
    0x02d0d800000
  ]
}

theorem bp32_stats :
    bp32Circuit.gates.size = 32 ∧ bp32Circuit.andDepth = 5 ∧ bp32Circuit.isCausal = true := by
  decide +kernel

/-- End-to-end kernel verification of the 32-AND baseline circuit on all 256 inputs. -/
theorem bp32_correct_lut : ∀ x : BitVec 8, bp32Circuit.eval x = aesSboxLut x := by
  decide +kernel

theorem bp32_correct_alg : ∀ x : BitVec 8, bp32Circuit.eval x = aesSboxAlg x :=
  witness_eq_alg bp32_correct_lut

end AesSboxMc

#print axioms AesSboxMc.gfInv_spec
#print axioms AesSboxMc.aesSbox_alg_eq_lut
#print axioms AesSboxMc.bp32_stats
#print axioms AesSboxMc.bp32_correct_lut
#print axioms AesSboxMc.bp32_correct_alg
