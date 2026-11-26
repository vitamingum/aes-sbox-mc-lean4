# Kernel-Verified Low-AND AES S-Box Circuits in Lean 4

[![Verify](https://github.com/vitamingum/aes-sbox-mc-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/vitamingum/aes-sbox-mc-lean4/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Independent, zero-Mathlib Lean 4 kernel-verified proofs (pinned to `leanprover/lean4:v4.36.0`) of low-AND FIPS-197 AES S-box circuits derived via an explicit **5-AND non-bilinear `GF(2^2)` product-recycling identity** and exact quadratic ANF SAT synthesis.

### Status Relative to Standing NIST Baselines (`usnistgov/Circuits`, Sept. 2026)

> **Note on priority & standing records:** The 29-AND and 30-AND (depth-4) circuits in this repository are **not world records**. As of September 2026, [NIST's public circuit repository](https://github.com/usnistgov/Circuits/blob/master/data/slp/aes/README.md) lists **28-AND** AES S-box circuits at **both AND-depth 4 and AND-depth 5** (contributed by Milad Nasr at Anthropic on 2026-09-24 / posted 2026-09-28, achieving a 13-AND output layer vs. our 15-AND output layer) and **35-AND** circuits at **AND-depth 3**.

| Circuit | #AND | AND-Depth | Status / Provenance | Formats |
| :--- | :---: | :---: | :--- | :--- |
| NIST `aes-sbox-a28-ad4-g134` | **28** | **4** | Standing NIST `AD=4` best (M. Nasr, Sept. 2026; 13-AND output layer) | [NIST repo](https://github.com/usnistgov/Circuits/blob/master/data/slp/aes/README.md) |
| NIST `aes-sbox-a28-ad5-g128` | **28** | **5** | Standing NIST `AD=5` best (M. Nasr, Sept. 2026; 128 total gates) | [NIST repo](https://github.com/usnistgov/Circuits/blob/master/data/slp/aes/README.md) |
| NIST `aes-sbox-a35-ad3-g139` | **35** | **3** | Standing NIST `AD=3` best (M. Nasr, Sept. 2026) | [NIST repo](https://github.com/usnistgov/Circuits/blob/master/data/slp/aes/README.md) |
| [`Witness29.lean`](Witness29.lean) | **29** | **5** | Independent Lean 4 proof (this repo; `9 + 5 + 3×5` recycling) | [Lean 4](Witness29.lean) · [SLP](circuits/aes_sbox_29_d5.slp) · [Bristol Fashion](circuits/aes_sbox_29_d5.bristol.txt) |
| [`Witness30Depth4.lean`](Witness30Depth4.lean) | **30** | **4** | Independent Lean 4 proof (this repo; `9 + 6 + 3×5` recycling) | [Lean 4](Witness30Depth4.lean) · [SLP](circuits/aes_sbox_30_d4.slp) · [Bristol Fashion](circuits/aes_sbox_30_d4.bristol.txt) |

**Active open frontiers targeted by `search/`:** `≤ 27` ANDs (any depth), `28` ANDs with fewer total gates / lower gate depth than NIST's listed points, and `< 35` ANDs at AND-depth `3`.

---

## 1. The 5-AND Non-Bilinear `GF(2^2)` Recycling Identity (Checkable in 30 Seconds)

In a normal-basis `GF(((2^2)^2)^2)` tower-field inversion of `X = A·Y + B·Y^16` (`A, B ∈ GF(2^4)`), Layer 1 computes `Δ = A·B + ν(A+B)^2` via three `GF(2^2)` multiplications (`3 × 3 = 9` ANDs), the middle layer computes `D = Δ⁻¹` (`5` ANDs at depth 3, or `6` ANDs at depth 2), and the output layer computes `(A·D, B·D)` via three paired `GF(2^2)` multiplications `(a·d, b·d)`.

In isolation, computing `(a·d, b·d)` over `(a1, a0, b1, b0, d1, d0)` strictly requires **6 ANDs** (proved UNSAT for 5 ANDs via exact quadratic ANF SAT). **However**, all three `GF(2^2)` partial products of `a·b` (`p0, p1, p2`) **already exist in Layer 1**. Using non-bilinear products `(a_i ⊕ d_j) ∧ (b_k ⊕ d_l)` and recycling `p0, p1` to cancel parasitic `a_i b_k` cross-terms computes `(a·d, b·d)` in **5 ANDs** at **0 extra depth** (minimum-literal optimal form, 39 total literals):

```text
Pre-existing Layer-1 gates (free — already computed for Δ = A·B + ν(A+B)^2):
  p0 = a1 & b1
  p1 = a0 & b0

5 new AND gates (replacing 6):
  q0 = (a0 ^ b1 ^ b0 ^ d0) & (d1 ^ d0)
  q1 = d1 & (a1 ^ a0 ^ b1 ^ d0)
  q2 = (a1 ^ d1) & (b1 ^ d0)
  q3 = (a0 ^ d0) & (a0 ^ b0 ^ d1)
  q4 = d0 & (a1 ^ b0 ^ d1)

Exact GF(2^2) normal-basis outputs (verified across all 64/64 inputs):
  (a*d)_1 = q3 ^ q4 ^ p1 ^ a0
  (a*d)_0 = q1 ^ q2 ^ p0
  (b*d)_1 = q0 ^ q2 ^ q3 ^ q4 ^ p0 ^ p1 ^ a0 ^ d0
  (b*d)_0 = q0 ^ q3 ^ p1 ^ a0 ^ d0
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
info: Witness29.lean:65:0: 'aesSbox29_mc_le_29' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:63:0: 'aesSbox30Depth4_stats' does not depend on any axioms
info: Witness30Depth4.lean:64:0: 'aesSbox30Depth4_correct_lut' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:65:0: 'aesSbox30Depth4_correct_alg' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:66:0: 'aesSbox30Depth4_mc_le_30_depth_le_4' depends on axioms: [propext, Quot.sound]
Build completed successfully (10 jobs).
```

### Independent Hostile Auditor (No Lean Required)

[`verify_witnesses.py`](verify_witnesses.py) has zero external dependencies, parses raw hex literals directly out of the `.lean` files (plus the exported `.slp` and Bristol Fashion circuits), checks strict causality, AND-depth, and absence of `sorry`/`native_decide`/`axiom`, and evaluates all 256 bytes scalar bit-by-bit against from-scratch `GF(2^8)` mod `0x11B` inversion + FIPS-197 affine (`0x63`):

```bash
python verify_witnesses.py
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
├── circuits/               # MIT-licensed NIST SLP (.slp) & MPC Bristol Fashion (.bristol.txt) circuits
│   ├── aes_sbox_29_d5.slp
│   ├── aes_sbox_29_d5.bristol.txt
│   ├── aes_sbox_30_d4.slp
│   └── aes_sbox_30_d4.bristol.txt
└── search/                 # Untrusted synthesis & search engines (SAT, Exact ANF, BP-XOR, C++20, CUDA)
    ├── anf_quad_synth.py   # Exact quadratic ANF monomial SAT synthesizer
    ├── anf_gf16_lns.py     # Joint GF(2^4) Quotient-ANF LNS engine
    ├── bp_xor_opt.py       # Boyar-Peralta minimum-distance linear SLP optimizer
    ├── cegar_lns.py        # Compressed-subspace incremental CEGAR SAT-LNS (CryptoMiniSat / CaDiCaL)
    ├── export_circuits.py  # Paar CSE exporter to .slp and Bristol Fashion
    ├── search_core.cpp     # C++20 bit-parallel GF(2) RREF engine + DIMACS SAT-LNS generator
    ├── search_cuda.cu      # Warp-cooperative CUDA Parallel Tempering engine (SM 8.9)
    ├── power_synth.py      # GF(2^8) power-map synthesis probes
    ├── alg_decomp.py       # Non-tower algebraic decomposition profiler
    └── sat_lns_driver.py   # Batch SAT-LNS runner
```

## License

Released under the [MIT License](LICENSE).
