# Kernel-Verified Low-AND AES S-Box Circuits in Lean 4

[![Verify](https://github.com/vitamingum/aes-sbox-mc-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/vitamingum/aes-sbox-mc-lean4/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Kernel-verified Lean 4 proofs (pinned to `leanprover/lean4:v4.36.0`, **zero Mathlib dependencies**) establishing two new upper bounds on the multiplicative complexity of the FIPS-197 AES S-box over `{AND, XOR, 1}`:

| Witness | AND Gates | AND-Depth | Record Broken | Formats |
| :--- | :---: | :---: | :--- | :--- |
| [`Witness29.lean`](Witness29.lean) | **29** | **5** | Boyar–Peralta (**32 → 29**) | [Lean 4](Witness29.lean) · [SLP](circuits/aes_sbox_29_d5.slp) · [Bristol Fashion](circuits/aes_sbox_29_d5.bristol.txt) |
| [`Witness30Depth4.lean`](Witness30Depth4.lean) | **30** | **4** | Bolzer–Duval–Minier Apr 2026 (**33 → 30 @ depth 4**) | [Lean 4](Witness30Depth4.lean) · [SLP](circuits/aes_sbox_30_d4.slp) · [Bristol Fashion](circuits/aes_sbox_30_d4.bristol.txt) |

---

## 1. The 5-AND Non-Bilinear `GF(2^2)` Recycling Identity (Checkable in 30 Seconds)

In a normal-basis `GF(((2^2)^2)^2)` tower-field inversion of `X = A·Y + B·Y^16` (`A, B ∈ GF(2^4)`), Layer 1 computes `Δ = A·B + ν(A+B)^2` via three `GF(2^2)` multiplications (`3 × 3 = 9` ANDs), the middle layer computes `D = Δ⁻¹` (`5` ANDs at depth 3, or `6` ANDs at depth 2), and the output layer computes `(A·D, B·D)` via three paired `GF(2^2)` multiplications `(a·d, b·d)`.

In isolation, computing `(a·d, b·d)` over `(a1, a0, b1, b0, d1, d0)` strictly requires **6 ANDs** (proved UNSAT for 5 ANDs via exact quadratic ANF SAT). **However**, all three `GF(2^2)` partial products of `a·b` (`p0, p1, p2`) **already exist in Layer 1**. Using non-bilinear products `(a_i ⊕ d_j) ∧ (b_k ⊕ d_l)` and recycling `p0, p1, p2` to cancel parasitic `a_i b_k` cross-terms computes `(a·d, b·d)` in **5 ANDs** at **0 extra depth**:

```text
Pre-existing Layer-1 gates (free — already computed for Δ = A·B + ν(A+B)^2):
  p0 = a1 & b1
  p1 = a0 & b0
  p2 = (a1 ^ a0) & (b1 ^ b0)

5 new AND gates (replacing 6):
  q0 = (a1 ^ b0 ^ d1) & (b1 ^ b0 ^ d1 ^ d0)
  q1 = (b1 ^ d1) & (a0 ^ b1 ^ b0 ^ d0)
  q2 = (a0 ^ b0 ^ d0) & (a0 ^ b1 ^ d1 ^ d0)
  q3 = (a1 ^ a0 ^ b1 ^ b0 ^ d1) & (b0 ^ d0)
  q4 = (b0 ^ d1 ^ d0) & (a1 ^ b1 ^ b0 ^ d0)

Exact GF(2^2) normal-basis outputs (verified across all 64/64 inputs):
  (a*d)_1 = q2 ^ q3 ^ p0 ^ p1 ^ p2 ^ a0 ^ b0 ^ d0
  (a*d)_0 = q1 ^ q4 ^ p0 ^ p1 ^ p2 ^ b1 ^ b0 ^ d0
  (b*d)_1 = q0 ^ q4 ^ p0 ^ d1 ^ d0
  (b*d)_0 = q0 ^ q1 ^ q2 ^ q4 ^ p0 ^ p1 ^ a0 ^ b1 ^ d1
```

Applied to all three `GF(2^2)` Karatsuba blocks:
* **`9 + 5 + 3 × 5 = 29` AND gates** at AND-depth **5** ([`Witness29.lean`](Witness29.lean))
* **`9 + 6 + 3 × 5 = 30` AND gates** at AND-depth **4** ([`Witness30Depth4.lean`](Witness30Depth4.lean))

---

## 2. Exact Lean 4 `#print axioms` Output & 60-Second Audit

Zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib downloads (`lean-toolchain` pinned to `leanprover/lean4:v4.36.0`):

```bash
lake build
```

```text
info: AesSboxMc.lean:352:0: 'AesSboxMc.gfInv_spec' depends on axioms: [propext, Quot.sound]
info: AesSboxMc.lean:353:0: 'AesSboxMc.aesSbox_alg_eq_lut' depends on axioms: [propext, Quot.sound]
info: AesSboxMc.lean:354:0: 'AesSboxMc.bp32_stats' does not depend on any axioms
info: AesSboxMc.lean:355:0: 'AesSboxMc.bp32_correct_lut' depends on axioms: [propext, Quot.sound]
info: AesSboxMc.lean:356:0: 'AesSboxMc.bp32_correct_alg' depends on axioms: [propext, Quot.sound]
info: Witness29.lean:62:0: 'aesSbox29_stats' does not depend on any axioms
info: Witness29.lean:63:0: 'aesSbox29_correct_lut' depends on axioms: [propext, Quot.sound]
info: Witness29.lean:64:0: 'aesSbox29_correct_alg' depends on axioms: [propext, Quot.sound]
info: Witness29.lean:65:0: 'aesSbox29_breaks_mc31' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:66:0: 'aesSbox30Depth4_stats' does not depend on any axioms
info: Witness30Depth4.lean:67:0: 'aesSbox30Depth4_correct_lut' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:68:0: 'aesSbox30Depth4_correct_alg' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:69: 'aesSbox30Depth4_breaks_mc31' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:70: 'aesSbox30Depth4_beats_depth4' depends on axioms: [propext, Quot.sound]
Build completed successfully (10 jobs).
```

### Independent Hostile Auditor (No Lean Required)

Skeptics do not need to trust Lean—[`verify_witnesses.py`](verify_witnesses.py) has zero external dependencies, parses raw hex literals directly out of the `.lean` files (plus the exported `.slp` and Bristol Fashion circuits), verifies strict causality, AND-depth, absence of `sorry`/`native_decide`/`axiom`, and evaluates all 256 bytes scalar bit-by-bit against from-scratch `GF(2^8)` mod `0x11B` inversion + FIPS-197 affine (`0x63`):

```bash
python verify_witnesses.py
```

```text
[PASS] GF(2^2) 5-AND identity | 64/64 inputs EXACT
[PASS] AesSboxMc.lean                     | AND=32 | depth=5 | causal=OK | no-sorry=OK | 256/256 EXACT
[PASS] Witness29.lean                     | AND=29 | depth=5 | causal=OK | no-sorry=OK | 256/256 EXACT
[PASS] Witness30Depth4.lean               | AND=30 | depth=4 | causal=OK | no-sorry=OK | 256/256 EXACT
[PASS] circuits/aes_sbox_29_d5.bristol.txt | AND=29 | depth=5 | XOR=222 INV= 4 | 256/256 EXACT
[PASS] circuits/aes_sbox_29_d5.slp        | AND=29 | depth=5 | XOR=222 INV= 4 | 256/256 EXACT
[PASS] circuits/aes_sbox_30_d4.bristol.txt | AND=30 | depth=4 | XOR=254 INV=22 | 256/256 EXACT
[PASS] circuits/aes_sbox_30_d4.slp        | AND=30 | depth=4 | XOR=254 INV=22 | 256/256 EXACT
```

---

## Repository Layout

The root contains **only** the minimal trusted verification core, pinned toolchain, hostile auditor, and license:

```text
.
├── AesSboxMc.lean          # Dual algebraic/LUT AES S-box spec, evaluator, depth/causality checker, 32-AND baseline
├── Witness29.lean          # Kernel-verified 29-AND, depth-5 AES S-box theorem
├── Witness30Depth4.lean    # Kernel-verified 30-AND, depth-4 AES S-box theorem
├── verify_witnesses.py     # Zero-dependency scalar hostile referee auditor (.lean + .slp + Bristol Fashion)
├── lean-toolchain          # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── lakefile.toml           # Zero-dependency Lake build manifest (no Mathlib)
├── lake-manifest.json
├── LICENSE                 # MIT License
├── circuits/               # Ready-to-pull NIST SLP (.slp) & MPC Bristol Fashion (.bristol.txt) circuits
│   ├── aes_sbox_29_d5.slp
│   ├── aes_sbox_29_d5.bristol.txt
│   ├── aes_sbox_30_d4.slp
│   └── aes_sbox_30_d4.bristol.txt
└── search/                 # Untrusted synthesis & search engines (SAT, Exact ANF, C++20, CUDA)
    ├── anf_quad_synth.py   # Exact quadratic ANF monomial SAT synthesizer (discovered the 6 -> 5 identity)
    ├── cegar_lns.py        # Compressed-subspace incremental CEGAR SAT-LNS (CryptoMiniSat / CaDiCaL)
    ├── export_circuits.py  # Paar CSE linear-layer exporter to .slp and Bristol Fashion
    ├── search_core.cpp     # C++20 bit-parallel GF(2) RREF engine + DIMACS SAT-LNS generator
    ├── search_cuda.cu      # Warp-cooperative CUDA Parallel Tempering engine (SM 8.9)
    ├── power_synth.py      # GF(2^8) power-map synthesis probes
    ├── alg_decomp.py       # Non-tower algebraic decomposition profiler
    └── sat_lns_driver.py   # Batch SAT-LNS runner
```

## License

Released under the [MIT License](LICENSE) so NIST (`usnistgov/Circuits`), MPC frameworks (MP-SPDZ, SCALE-MAMBA, EMP), and hardware/bitsliced cryptographic libraries can pull the `.slp`, Bristol Fashion, and Lean 4 artifacts directly without restriction.
