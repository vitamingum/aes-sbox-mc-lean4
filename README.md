# Kernel-Verified AES [Inv]S-Box Pareto Improvements in Lean 4

[![Verify](https://github.com/vitamingum/aes-sbox-mc-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/vitamingum/aes-sbox-mc-lean4/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Zero-Mathlib, **Lean 4 kernel-verified** (`leanprover/lean4:v4.36.0`, `decide +kernel`, zero `sorry`, zero `native_decide`) `{AND, XOR, XNOR}` (0-`NOT`) FIPS-197 Forward and Inverse AES S-box circuits advancing the Pareto frontier beyond **every circuit in NIST's full `usnistgov/Circuits` directories** (`aes-sbox/`: 111 circuits; `aes-invsbox/`: 103 circuits; pinned at commit [`12030e3`](https://github.com/usnistgov/Circuits/tree/12030e3/data/slp/aes), 2026-11-26), alongside our independent 5-AND non-bilinear `GF(2^2)` product-recycling circuits (`Witness29.lean`, `Witness30Depth4.lean`).

---

## 1. New Kernel-Verified Pareto Points vs. Full NIST Repository (`12030e3`)

Every circuit below was checked programmatically against **all 111 forward `aes-sbox/` and all 103 inverse `aes-invsbox/` files** at `usnistgov/Circuits@12030e3` via [`search/check_vs_nist_full.py`](search/check_vs_nist_full.py) (zero ties, zero dominated circuits). Each Lean 4 witness certifies all four metrics `(A, AD, G, GD)` plus `256/256` exact equivalence with both the FIPS-197 LUT and algebraic `GF(2^8)` inversion mod `0x11B` (`BitVec 256` kernel-verified reflection in `AesSboxSlp.lean`, ~1 s per witness).

*Scope & Attribution:* All eight circuits below are XOR/XNOR linear-layer re-optimizations (using our 16-core C++20 global Huffman-deadline RNBP synthesizer [`search/opt_linear_a28.cpp`](search/opt_linear_a28.cpp) and convex-window Destroy-and-Repair Linear-DAG SA-LNS + exact 2-exit MITM optimizer [`search/opt_dag_lns.cpp`](search/opt_dag_lns.cpp)) built over the 28-AND and 35-AND/AD=3 nonlinear AND skeletons contributed to NIST by Milad Nasr (@ Anthropic) and NIST's circuit complexity team (including adapting NIST's `GD=14`-capable forward 28-AND skeleton to the inverse S-box). **The pure multiplicative-complexity frontiers (`≤ 27` ANDs at any depth, and `≤ 34` ANDs at AND-depth 3) remain open.**

### Inverse AES S-Box (`aes-invsbox/`, vs. all 103 NIST circuits @ `12030e3`)

| Lean 4 Witness | `#AND` (*A*) | `AD` | `#Gates` (*G*) | `GD` | `XX` (*X* / *XN*) | Exact Status vs. Full NIST `aes-invsbox/` (`12030e3`) | Files |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| [`WitnessInvA28D4G186GD14.lean`](WitnessInvA28D4G186GD14.lean) | **28** | **4** | **186** | **14** | **158** (122 / 36) | **New directory-wide min `GD` at `A=28`** (`GD=14 < 15`; no `GD=14` exists in `aes-invsbox/` at `A=28`, neither AD=4 nor AD=5). Strictly dominates 4 NIST circuits including `aes-invsbox-a28-ad4-g202-gd15` (−16 gates, −1 depth). | [Lean 4](WitnessInvA28D4G186GD14.lean) · [NCFF](circuits/aes-invsbox-a28-ad4-g186-gd14-xx158-36.circ.txt) |
| [`WitnessInvA35D3G171GD13.lean`](WitnessInvA35D3G171GD13.lean) | **35** | **3** | **171** | **13** | **136** (106 / 30) | **New directory-wide min `GD` at `A≤35, AD=3`** (`GD=13 < 14`; no `GD=13` exists in `aes-invsbox/` at `AD=3`). Strictly dominates `aes-invsbox-a35-ad3-g190-gd14` (−19 gates, −1 depth) and `g172-gd15` (−1 gate, −2 depth). | [Lean 4](WitnessInvA35D3G171GD13.lean) · [NCFF](circuits/aes-invsbox-a35-ad3-g171-gd13-xx136-30.circ.txt) |
| [`WitnessInvA35D3G147GD26.lean`](WitnessInvA35D3G147GD26.lean) | **35** | **3** | **147** | **26** | **112** (87 / 25) | **New directory-wide min `G` at `A≤35, AD=3`** (`G=147 < 149`). Strictly dominates `aes-invsbox-a35-ad3-g149-gd26` (−2 gates at same `GD=26`). | [Lean 4](WitnessInvA35D3G147GD26.lean) · [NCFF](circuits/aes-invsbox-a35-ad3-g147-gd26-xx112-25.circ.txt) |

Additional verified nondominated Inverse S-box NCFF circuits in `circuits/`:
* `aes-invsbox-a35-ad3-g148-gd25-xx113-26.circ.txt` (strictly dominates `g149-gd26` on both `G` and `GD`), `aes-invsbox-a35-ad3-g149-gd24-xx114-27.circ.txt` (strictly dominates `g149-gd26` on `GD`), and intermediate `A=28, AD=5` trade-off points `g127-gd25` and `g128-gd24` (between NIST's `g126-gd27` and `g129-gd22`).

### Forward AES S-Box (`aes-sbox/`, vs. all 111 NIST circuits @ `12030e3`)

| Lean 4 Witness | `#AND` (*A*) | `AD` | `#Gates` (*G*) | `GD` | `XX` (*X* / *XN*) | Exact Status vs. Full NIST `aes-sbox/` (`12030e3`) | Files |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| [`WitnessA28D4G174GD14.lean`](WitnessA28D4G174GD14.lean) | **28** | **4** | **174** | **14** | **146** (101 / 45) | **New directory-wide min `G` at `A=28, AD=4, GD=14`** (`G=174 < 176`). Strictly dominates 5 NIST circuits including `aes-sbox-a28-ad4-g176-gd14` (−2 gates at same `GD=14`). | [Lean 4](WitnessA28D4G174GD14.lean) · [NCFF](circuits/aes-sbox-a28-ad4-g174-gd14-xx146-45.circ.txt) |
| [`WitnessA35D3G166GD14.lean`](WitnessA35D3G166GD14.lean) | **35** | **3** | **166** | **14** | **131** (92 / 39) | **Strictly dominates** NIST `aes-sbox-a35-ad3-g172-gd14` (−6 gates at same `GD=14`). | [Lean 4](WitnessA35D3G166GD14.lean) · [NCFF](circuits/aes-sbox-a35-ad3-g166-gd14-xx131-39.circ.txt) |
| [`WitnessA35D3G180GD13.lean`](WitnessA35D3G180GD13.lean) | **35** | **3** | **180** | **13** | **145** (105 / 40) | **Strictly dominates** NIST `aes-sbox-a35-ad3-g183-gd13` (−3 gates at same `GD=13`). | [Lean 4](WitnessA35D3G180GD13.lean) · [NCFF](circuits/aes-sbox-a35-ad3-g180-gd13-xx145-40.circ.txt) |
| [`WitnessA35D3G140GD25.lean`](WitnessA35D3G140GD25.lean) | **35** | **3** | **140** | **25** | **105** (70 / 35) | **Strictly dominates** NIST `aes-sbox-a35-ad3-g141-gd25` (−1 gate at same `GD=25`). | [Lean 4](WitnessA35D3G140GD25.lean) · [NCFF](circuits/aes-sbox-a35-ad3-g140-gd25-xx105-35.circ.txt) |
| [`WitnessA28G127.lean`](WitnessA28G127.lean) | **28** | 5 | **127** | 23 | **99** (62 / 37) | **New nondominated Pareto trade-off point** between NIST `aes-sbox-a28-ad5-g124-gd27` and `aes-sbox-a28-ad5-g128-gd20`. | [Lean 4](WitnessA28G127.lean) · [NCFF](circuits/aes-sbox-a28-ad5-g127-gd23-xx99-37.circ.txt) |

Additional verified nondominated Forward S-box NCFF circuits in `circuits/`:
* `aes-sbox-a35-ad3-g141-gd24-xx106-34.circ.txt` (strictly dominates NIST `g141-gd25` on `GD`), `aes-sbox-a28-ad4-g136-gd19-xx108-42.circ.txt` (new trade-off point between NIST `g134-gd20` and `g141-gd16`), and `aes-sbox-a28-ad5-g125-gd26` / `g126-gd25` (new trade-off points between NIST `g124-gd27` and `g128-gd20`).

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
info: AesSboxSlp.lean:346:0: 'AesSboxSlp.aesInvSbox_alg_eq_lut' depends on axioms: [propext, Quot.sound]
info: AesSboxSlp.lean:347:0: 'AesSboxSlp.aesInvSbox_left_inv' depends on axioms: [propext, Quot.sound]
info: AesSboxSlp.lean:348:0: 'AesSboxSlp.eval_eq_aesSboxLut_of_evalAll256' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AesSboxSlp.lean:349:0: 'AesSboxSlp.eval_eq_aesInvSboxLut_of_evalAll256' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Witness29.lean:65:0: 'aesSbox29_mc_le_29' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:66:0: 'aesSbox30Depth4_mc_le_30_depth_le_4' depends on axioms: [propext, Quot.sound]
info: WitnessA28G127.lean:162:0: 'WitnessA28G127.aesSbox_a28_ad5_g127_gd23_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
info: WitnessA35D3G166GD14.lean:201:0: 'WitnessA35D3G166GD14.aesSbox_a35_ad3_g166_gd14_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
info: WitnessA35D3G180GD13.lean:215:0: 'WitnessA35D3G180GD13.aesSbox_a35_ad3_g180_gd13_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
info: WitnessA35D3G140GD25.lean:175:0: 'WitnessA35D3G140GD25.aesSbox_a35_ad3_g140_gd25_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
info: WitnessInvA35D3G171GD13.lean:206:0: 'WitnessInvA35D3G171GD13.aesInvSbox_a35_ad3_g171_gd13_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
info: WitnessInvA35D3G147GD26.lean:182:0: 'WitnessInvA35D3G147GD26.aesInvSbox_a35_ad3_g147_gd26_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
info: WitnessA28D4G174GD14.lean:211:0: 'WitnessA28D4G174GD14.aesSbox_a28_ad4_g174_gd14_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
info: WitnessInvA28D4G186GD14.lean:223:0: 'WitnessInvA28D4G186GD14.aesInvSbox_a28_ad4_g186_gd14_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (37 jobs).
```

### Independent Hostile Auditor (No Lean Required)

[`verify_witnesses.py`](verify_witnesses.py) has zero external dependencies, parses every `.lean` witness and every `.circ.txt` / `.slp` / `.bristol.txt` circuit directly, checks strict causality, exact `(A, AD, G, GD, XX)` tallies, and absence of `sorry`/`native_decide`/`axiom`, and evaluates all 256 bytes scalar bit-by-bit against from-scratch `GF(2^8)` mod `0x11B` inversion + FIPS-197 forward/inverse affine maps:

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

## License

Released under the [MIT License](LICENSE).
