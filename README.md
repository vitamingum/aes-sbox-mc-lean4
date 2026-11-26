# Kernel-Verified AES S-Box Circuit Records in Lean 4

[![Verify](https://github.com/vitamingum/aes-sbox-mc-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/vitamingum/aes-sbox-mc-lean4/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Zero-Mathlib, **Lean 4 kernel-verified** (`leanprover/lean4:v4.36.0`, `decide +kernel`, zero `sorry`, zero `native_decide`, `#print axioms` = `[propext, Quot.sound]`) `{AND, XOR, XNOR}` (0-`NOT`) FIPS-197 AES S-box circuits advancing multiple Pareto frontiers beyond [NIST's `usnistgov/Circuits` AES S-box tables](https://github.com/usnistgov/Circuits/blob/master/data/slp/aes/aes-sbox/README.md) (as of Nov. 2026), alongside our independent 5-AND non-bilinear `GF(2^2)` product-recycling circuits (`Witness29.lean`, `Witness30Depth4.lean`).

---

## 1. New Kernel-Verified Pareto Records vs. NIST `usnistgov/Circuits`

All four circuits below are explicitly represented over `{AND, XOR, XNOR}` (zero `NOT` gates) and certified in Lean 4's kernel for **all four NIST metrics** `(A, AD, G, GD)` plus `256/256` bit-exactness against both the FIPS-197 LUT (`aesSboxLut`) and algebraic `GF(2^8)` inversion mod `0x11B` (`aesSboxAlg`).

*Attribution:* The underlying 28-AND (`AD=4, 5`) and 35-AND (`AD=3`) nonlinear skeletons originate from the September 2026 NIST contributions of Milad Nasr (@ Anthropic) and NIST's circuit complexity team; the new Pareto-dominant circuits below were discovered via our 16-core C++20 global Huffman-deadline RNBP synthesizer (`search/opt_linear_a28.cpp`), `GF(2^8)` automorphism + `GL(2, F_2)` gate-transform search, and convex-window Destroy-and-Repair Linear-DAG SA-LNS + exact 2-exit MITM optimizer (`search/opt_dag_lns.cpp`).

| Frontier Category | New Circuit (This Repo) | `#AND` (*A*) | AND-Depth (*AD*) | `#Gates` (*G*) | Gate-Depth (*GD*) | `XX` (*X* / *XN*) | Standing NIST Point Improved (`usnistgov/Circuits`) | Verification |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **`A=28` Overall Min Gates** | [`WitnessA28G127.lean`](WitnessA28G127.lean) | **28** | 5 | **127** | 23 | **99** (62 / 37) | Beats NIST `A=28` overall min **`G=128`** (`AD=5, GD=20, XX=100`); first `A=28` with `XX < 100` | [Lean 4](WitnessA28G127.lean) · [NCFF](circuits/aes-sbox-a28-ad5-g127-gd23-xx99-37.circ.txt) |
| **`A=28, AD=4` Min Gates** | [`WitnessA28D4G132.lean`](WitnessA28D4G132.lean) | **28** | **4** | **132** | 22 | **104** (64 / 40) | Beats NIST `A=28/AD=4` listed min **`G=134`** (`GD=20, XX=106`) | [Lean 4](WitnessA28D4G132.lean) · [NCFF](circuits/aes-sbox-a28-ad4-g132-gd22-xx104-40.circ.txt) |
| **`A≤35, AD=3` Min Gate-Depth** | [`WitnessA35D3GD14.lean`](WitnessA35D3GD14.lean) | **35** | **3** | **172** | **14** | **137** (102 / 35) | Beats NIST `A≤35/AD=3` min **`GD=15`** (`G=157`); first `A≤35/AD=3` at **`GD=14`** | [Lean 4](WitnessA35D3GD14.lean) · [NCFF](circuits/aes-sbox-a35-ad3-g172-gd14-xx137-35.circ.txt) |
| **`A=35, AD=3` Strict Domination** | [`WitnessA35D3G140GD25.lean`](WitnessA35D3G140GD25.lean) | **35** | **3** | **140** | **25** | **105** (70 / 35) | Strictly dominates NIST `A=35/AD=3` **`G=141, GD=25`** (`G=140 < 141` at `GD=25`) | [Lean 4](WitnessA35D3G140GD25.lean) · [NCFF](circuits/aes-sbox-a35-ad3-g140-gd25-xx105-35.circ.txt) |

Additional verified NCFF-0.1-2026 Pareto points included in `circuits/` (audited 256/256 by `verify_witnesses.py`):
* [`aes-sbox-a28-ad4-g136-gd19-xx108-42.circ.txt`](circuits/aes-sbox-a28-ad4-g136-gd19-xx108-42.circ.txt) — `A=28, AD=4, G=136, GD=19` (new intermediate Pareto point between NIST's `G=134/GD=20` and `G=141/GD=16`).
* [`aes-sbox-a35-ad3-g141-gd24-xx106-34.circ.txt`](circuits/aes-sbox-a35-ad3-g141-gd24-xx106-34.circ.txt) — `A=35, AD=3, G=141, GD=24` (strictly dominates NIST's `G=141/GD=25` on gate depth).

---

## 2. Exact Lean 4 `#print axioms` Output & 60-Second Audit

Zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib downloads (`lean-toolchain` pinned to `leanprover/lean4:v4.36.0`):

```bash
lake build
```

```text
info: AesSboxMc.lean:353:0: 'AesSboxMc.gfInv_spec' depends on axioms: [propext, Quot.sound]
info: AesSboxMc.lean:354:0: 'AesSboxMc.aesSbox_alg_eq_lut' depends on axioms: [propext, Quot.sound]
info: AesSboxMc.lean:355:0: 'AesSboxMc.bp32_stats' does not depend on any axioms
info: AesSboxMc.lean:356:0: 'AesSboxMc.bp32_correct_lut' depends on axioms: [propext, Quot.sound]
info: AesSboxMc.lean:357:0: 'AesSboxMc.bp32_correct_alg' depends on axioms: [propext, Quot.sound]
info: Witness29.lean:62:0: 'aesSbox29_stats' does not depend on any axioms
info: Witness29.lean:63:0: 'aesSbox29_correct_lut' depends on axioms: [propext, Quot.sound]
info: Witness29.lean:64:0: 'aesSbox29_correct_alg' depends on axioms: [propext, Quot.sound]
info: Witness29.lean:65:0: 'aesSbox29_mc_le_29' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:63:0: 'aesSbox30Depth4_stats' does not depend on any axioms
info: Witness30Depth4.lean:64:0: 'aesSbox30Depth4_correct_lut' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:65:0: 'aesSbox30Depth4_correct_alg' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:66:0: 'aesSbox30Depth4_mc_le_30_depth_le_4' depends on axioms: [propext, Quot.sound]
info: WitnessA28G127.lean:162:0: 'WitnessA28G127.aesSbox_a28_ad5_g127_gd23_cert' depends on axioms: [propext, Quot.sound]
info: WitnessA28D4G132.lean:167:0: 'WitnessA28D4G132.aesSbox_a28_ad4_g132_gd22_cert' depends on axioms: [propext, Quot.sound]
info: WitnessA35D3G140GD25.lean:175:0: 'WitnessA35D3G140GD25.aesSbox_a35_ad3_g140_gd25_cert' depends on axioms: [propext, Quot.sound]
info: WitnessA35D3GD14.lean:207:0: 'WitnessA35D3GD14.aesSbox_a35_ad3_g172_gd14_cert' depends on axioms: [propext, Quot.sound]
Build completed successfully (25 jobs).
```

### Independent Hostile Auditor (No Lean Required)

[`verify_witnesses.py`](verify_witnesses.py) has zero external dependencies, parses every `.lean` witness and every `.circ.txt` / `.slp` / `.bristol.txt` circuit directly, checks strict causality, exact `(A, AD, G, GD, XX)` tallies, and absence of `sorry`/`native_decide`/`axiom`, and evaluates all 256 bytes scalar bit-by-bit against from-scratch `GF(2^8)` mod `0x11B` inversion + FIPS-197 affine (`0x63`):

```bash
python verify_witnesses.py
```

---

## 3. Independent 5-AND Non-Bilinear `GF(2^2)` Product-Recycling Identity (`Witness29` / `Witness30Depth4`)

Separately from NIST's 28-AND 13-AND-output-layer circuits, this repository also contains our independently derived 29-AND (depth 5) and 30-AND (depth 4) constructions based on an explicit **39-literal minimum-weight 5-AND non-bilinear `GF(2^2)` product-recycling identity** (checkable in 30 seconds):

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
* **`9 + 5 + 3 × 5 = 29` AND gates** at AND-depth **5** ([`Witness29.lean`](Witness29.lean) · [SLP](circuits/aes_sbox_29_d5.slp) · [Bristol Fashion](circuits/aes_sbox_29_d5.bristol.txt))
* **`9 + 6 + 3 × 5 = 30` AND gates** at AND-depth **4** ([`Witness30Depth4.lean`](Witness30Depth4.lean) · [SLP](circuits/aes_sbox_30_d4.slp) · [Bristol Fashion](circuits/aes_sbox_30_d4.bristol.txt))

---

## Repository Layout

The root contains **only** the minimal trusted Lean 4 verification core, pinned toolchain, hostile auditor, and MIT license:

```text
.
├── AesSboxMc.lean            # Dual algebraic/LUT AES S-box spec + canonical XAG evaluator + 32-AND baseline
├── AesSboxSlp.lean           # Explicit {AND, XOR, XNOR} SLP evaluator certifying (A, AD, G, GD) in Lean 4 kernel
├── WitnessA28G127.lean       # Kernel-verified A=28, AD=5, G=127, GD=23 (XX=99) new overall A=28 min-gate record
├── WitnessA28D4G132.lean     # Kernel-verified A=28, AD=4, G=132, GD=22 (XX=104) new A=28/AD=4 min-gate record
├── WitnessA35D3GD14.lean     # Kernel-verified A=35, AD=3, G=172, GD=14 (XX=137) new A<=35/AD=3 min-GD record
├── WitnessA35D3G140GD25.lean # Kernel-verified A=35, AD=3, G=140, GD=25 (XX=105) dominating NIST G=141/GD=25
├── Witness29.lean            # Independent kernel-verified 29-AND, depth-5 circuit (5-AND GF(2^2) recycling)
├── Witness30Depth4.lean      # Independent kernel-verified 30-AND, depth-4 circuit (5-AND GF(2^2) recycling)
├── verify_witnesses.py       # Zero-dependency scalar hostile auditor (.lean + .circ.txt + .slp + .bristol.txt)
├── lean-toolchain            # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── lakefile.toml             # Zero-dependency Lake build manifest (no Mathlib)
├── lake-manifest.json
├── LICENSE                   # MIT License
├── circuits/                 # MIT-licensed NCFF-0.1-2026 (.circ.txt), NIST (.slp), & Bristol Fashion circuits
└── search/                   # Untrusted synthesis & optimization engines (C++20, CUDA, SAT, Exact Quotient-ANF)
```

## License

Released under the [MIT License](LICENSE).
