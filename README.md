# Kernel-Verified Low-AND AES S-Box Circuits in Lean 4

Zero-trust, kernel-verified Lean 4 proofs establishing two new upper bounds on the multiplicative complexity (over `{AND, XOR, 1}`) of the FIPS-197 AES S-box:

| Lean 4 Witness | Theorem | AND Gates | AND-Depth | Improvement | Kernel Axioms |
| :--- | :--- | :---: | :---: | :--- | :--- |
| [`Witness29.lean`](Witness29.lean) | `aesSbox29_breaks_mc31` | **29** | **5** | Beats Boyar–Peralta (**32 → 29**) | `[propext, Quot.sound]` |
| [`Witness30Depth4.lean`](Witness30Depth4.lean) | `aesSbox30Depth4_beats_depth4` | **30** | **4** | Beats Bolzer–Duval–Minier Apr 2026 (**33 → 30 @ depth 4**) | `[propext, Quot.sound]` |
| [`AesSboxMc.lean`](AesSboxMc.lean) | `bp32_correct_alg` | 32 | 5 | Verified Boyar–Peralta baseline | `[propext, Quot.sound]` |

Every proof compiles in pure Lean 4 (`v4.36.0`, **zero Mathlib dependencies**) using kernel-only `decide +kernel`, **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**.

---

## Quick Verification

### 1. Zero-Trust Lean 4 Kernel Verification

```bash
lake build
```

Expected output (takes ~40 s total across `AesSboxMc`, `Witness29`, and `Witness30Depth4`):

```text
info: AesSboxMc.lean:352:0: 'AesSboxMc.gfInv_spec' depends on axioms: [propext, Quot.sound]
info: AesSboxMc.lean:353:0: 'AesSboxMc.aesSbox_alg_eq_lut' depends on axioms: [propext, Quot.sound]
info: AesSboxMc.lean:354:0: 'AesSboxMc.bp32_stats' does not depend on any axioms
info: Witness29.lean:62:0: 'aesSbox29_stats' does not depend on any axioms
info: Witness29.lean:63:0: 'aesSbox29_correct_lut' depends on axioms: [propext, Quot.sound]
info: Witness29.lean:64:0: 'aesSbox29_correct_alg' depends on axioms: [propext, Quot.sound]
info: Witness29.lean:65:0: 'aesSbox29_breaks_mc31' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:66:0: 'aesSbox30Depth4_stats' does not depend on any axioms
info: Witness30Depth4.lean:67:0: 'aesSbox30Depth4_correct_lut' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:68:0: 'aesSbox30Depth4_correct_alg' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:69:0: 'aesSbox30Depth4_breaks_mc31' depends on axioms: [propext, Quot.sound]
info: Witness30Depth4.lean:70:0: 'aesSbox30Depth4_beats_depth4' depends on axioms: [propext, Quot.sound]
Build completed successfully (10 jobs).
```

### 2. Independent Zero-Dependency Python Referee Check

```bash
python verify_witnesses.py
```

Parses the raw hex gate/output masks directly from `AesSboxMc.lean`, `Witness29.lean`, and `Witness30Depth4.lean`, verifies strict causality and AND-depth, and checks all 256 inputs scalar bit-by-bit against from-scratch `GF(2^8)` mod `0x11B` inversion + FIPS-197 affine (`0x63`).

---

## Mathematical Mechanism: Non-Bilinear `GF(2^2)` Product Recycling

In a normal-basis `GF(((2^2)^2)^2)` tower-field inversion of `X = A·Y + B·Y^16` (`A, B ∈ GF(2^4)`):

1. **Layer 1 (`9` ANDs, depth 1):** Computes `Δ = A·B + ν(A+B)^2` using three `GF(2^2)` multiplications (`3 × 3 = 9` ANDs).
2. **Middle Layer (`5` ANDs @ depth 3, or `6` ANDs @ depth 2):** Computes `D = Δ⁻¹ ∈ GF(2^4)`.
3. **Output Layer (normally `18` ANDs, reduced here to `15` ANDs at 0 extra depth):** Computes `(B·D, A·D)` via three paired `GF(2^2)` multiplications `(a·d, b·d)`.

Using exact quadratic ANF monomial SAT synthesis ([`anf_quad_synth.py`](anf_quad_synth.py)):
* In isolation (without `a·b`), computing `(a·d, b·d)` in `GF(2^2)` over 6 inputs `(a1, a0, b1, b0, d1, d0)` strictly requires **≥ 6 ANDs** (`UNSAT` in `4.45 s`).
* **However**, non-bilinear products `(a_i ⊕ d_j) ∧ (b_k ⊕ d_l) = a_i b_k ⊕ a_i d_l ⊕ b_k d_j ⊕ d_j d_l` pack both `a·d` and `b·d` terms into one AND gate while producing parasitic `a_i b_k` cross-terms—and **all three `GF(2^2)` partial products of `a·b` ALREADY exist in Layer 1** (`p0 = a1 & b1`, `p1 = a0 & b0`, `p2 = (a1 ^ a0) & (b1 ^ b0)`). Recycling them cancels the cross-terms at **0 AND cost and 0 depth cost**:

```text
Pre-existing Layer-1 gates (free):
  p0 = a1 & b1
  p1 = a0 & b0
  p2 = (a1 ^ a0) & (b1 ^ b0)

5 new AND gates (replacing 6):
  q0 = (a1 ^ b0 ^ d1) & (b1 ^ b0 ^ d1 ^ d0)
  q1 = (b1 ^ d1) & (a0 ^ b1 ^ b0 ^ d0)
  q2 = (a0 ^ b0 ^ d0) & (a0 ^ b1 ^ d1 ^ d0)
  q3 = (a1 ^ a0 ^ b1 ^ b0 ^ d1) & (b0 ^ d0)
  q4 = (b0 ^ d1 ^ d0) & (a1 ^ b1 ^ b0 ^ d0)

Exact GF(2^2) outputs (verified on all 64/64 inputs):
  (a*d)_1 = q2 ^ q3 ^ p0 ^ p1 ^ p2 ^ a0 ^ b0 ^ d0
  (a*d)_0 = q1 ^ q4 ^ p0 ^ p1 ^ p2 ^ b1 ^ b0 ^ d0
  (b*d)_1 = q0 ^ q4 ^ p0 ^ d1 ^ d0
  (b*d)_0 = q0 ^ q1 ^ q2 ^ q4 ^ p0 ^ p1 ^ a0 ^ b1 ^ d1
```

Applying this `6 → 5` identity to all three `GF(2^2)` Karatsuba blocks yields:
* `9 + 5 + 3 × 5 = 29` AND gates at AND-depth `5` ([`Witness29.lean`](Witness29.lean))
* `9 + 6 + 3 × 5 = 30` AND gates at AND-depth `4` ([`Witness30Depth4.lean`](Witness30Depth4.lean))

---

## Repository Contents

### Trusted Lean 4 Verification Core
* [`AesSboxMc.lean`](AesSboxMc.lean) — Dual AES S-box specification (`aesSboxAlg` via `GF(2^8)` mod `0x11B` + FIPS-197 affine vs explicit 256-byte `aesSboxLut`), canonical `AndCircuit` evaluator, `andDepth`, `isCausal`, witness predicates (`IsAesSboxWitness31`, `IsAesSboxWitness32Depth4`), and verified 32-AND baseline (`bp32Circuit`).
* [`Witness29.lean`](Witness29.lean) — Kernel-verified **29-AND, depth-5** AES S-box proof (`aesSbox29`).
* [`Witness30Depth4.lean`](Witness30Depth4.lean) — Kernel-verified **30-AND, depth-4** AES S-box proof (`aesSbox30Depth4`).
* [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json) — Lean `v4.36.0` build configuration (no external dependencies).
* [`verify_witnesses.py`](verify_witnesses.py) — Standalone zero-dependency scalar verifier.

### Untrusted Search & Synthesis Engines
* [`anf_quad_synth.py`](anf_quad_synth.py) — Exact quadratic ANF monomial SAT synthesizer (`CaDiCaL` / `CryptoMiniSat`) that discovered the `6 → 5` non-bilinear recycling identity and proved `6 → 5` UNSAT without `a·b`.
* [`cegar_lns.py`](cegar_lns.py) — Compressed-subspace incremental CEGAR SAT-LNS engine supporting both native-XOR `CryptoMiniSat` (`pycryptosat`) and `CaDiCaL 1.9.5` (`python-sat`) with automatic Lean 4 export and verification.
* [`search_core.cpp`](search_core.cpp) — Single-file C++20 reference engine (`uint64_t[4]` bit-parallel truth tables, `GF(2)` RREF rank/residual scorer, canonical symmetry breaking, DIMACS CNF SAT-LNS generator & decoder, automated Lean 4 witness emitter).
* [`search_cuda.cu`](search_cuda.cu) — Warp-cooperative CUDA Parallel Tempering engine (`1 warp = 1 chain`, SM 8.9 Ada Lovelace, `~10M+` full `GF(2)` evals/sec on an RTX 4070 Ti).
* [`power_synth.py`](power_synth.py), [`alg_decomp.py`](alg_decomp.py), [`sat_lns_driver.py`](sat_lns_driver.py) — Power-map factorization & algebraic decomposition analysis (`x^254 ~ x^13 ∘ x^19`, Feistel quadratic pre-whiteners, batch SAT driver).

---

## Building the C++20 and CUDA Engines

```bash
# C++20 reference engine (GCC / Clang)
g++ -std=c++20 -O3 -march=native search_core.cpp -o search_core
./search_core --verify-baseline

# C++20 reference engine (MSVC)
cl /std:c++20 /O2 /EHsc /W4 search_core.cpp /Fe:search_core.exe

# CUDA Parallel Tempering engine (adjust -arch for your GPU)
nvcc -O3 -std=c++20 -arch=sm_89 search_cuda.cu -o search_cuda
```
