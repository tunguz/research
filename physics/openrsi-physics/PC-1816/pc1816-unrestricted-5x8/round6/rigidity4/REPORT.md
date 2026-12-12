# PC-1816 Round 6 — Track 3 (`rigidity4`): Full 6D MUB-Triple Completion Uniqueness, Widened Local Rigidity, True `O_Cabello` / 5D Real Global Proofs, and High-Outcome POVM Search

**Scope & Status:** All artifacts live exclusively under `round6/rigidity4/`. Frozen prior rounds (`followup/`, `round3/`, `round4/`, `round5/` — `292/292` SHA-256 entries), sibling Round 6 directories (`round6/rigidity_c2/`, `round6/proj13/`, `round6/lib8to11/`, `round6/verify/`), `nonmax/`, `RESULTS.md`, and `HANDOFF.md` are untouched. The global unrestricted `4×B` uniqueness conjecture (over all `18D` projective quadruples and all non-projective POVMs) remains **OPEN** globally, as does the general `5×8` / `6×7` minimum-settings problem. *(The 4-outcome `ℂ^3` `f_{C2} <= 1` conjecture is owned separately by `round6/rigidity_c2/`.)*

Every claim carries an explicit tag: `exact` (zero floating-point proof steps, independently replayed on stock macOS Python 3.9.6 stdlib with assertions enabled and `-O` rejected), `numerical`, `negative search`, or `literature`. Every numerical figure matches an archived JSON receipt in `results/` or exact verifier stdout; **no unserialized sample vectors appear anywhere in this report**.

**Replay & Footprint Summary (vs. Round 6 Budgets):**
- **One-command sandboxed replay:** `cd round6/rigidity4 && bash verify_all.sh` (`~52 s` wall time on stock `python3 -B`, well inside the `<= 180 s` cap; rejects `-O`).
- **Total compressed certificates:** `22,328,388 B` = **`21.29 MiB`** (`8.52%` of the `<= 250 MiB` cap), zero compiled `.so`/`.dylib` binaries shipped, zero `__pycache__`.
- **Total hostile negative controls rejected:** **`51 / 51`** (`14 + 16 + 21`, exceeding the `>= 40` target).
- **Total exact Yakubovich S-lemma `D`-leaves verified:** **`141,544`** (`134,901` unique dual certificates) + **`663`** exact `H`-leaves into the widened 6D Hesse ball + **`105×105`** exact integer quartic SOS certificate + degree-6 exact rational Sturm proof.

---

## Executive Summary

| Result | Scope (All Complex `ℂ^3 ⊗ ℂ^3` States `G` & All Finite Complex Bob POVMs) | Label | Standalone Exact Verifier / Receipt |
|---|---|---|---|
| **Thm C6-U3 (LANDMARK 6D)** | **Full 6D global completion of *any* qutrit MUB triple:** for any 3 MUBs `{A_0, A_1, A_2}` in `ℂ^3` and **ALL `B_3 ∈ U(3)`**, `W(A_0, A_1, A_2, B_3) ≠ ∅` iff `B_3 ~ M_3` (4th Hesse MUB, up to column perm & phases), where `W = {I_3/3}`. Single nonsingular rational chart, `|Stab|=108` (`54U+54A`), `AFFINE-32`/`AFFINE-64`, `X=24,793`, `H=663`, `D=51,223` (`49,616` unique), `S=76,678`, `max_d=35`. Subsumes `C5_d_OM3`, `C5_d_SO3`, `C4_dsym_SO3`, `C3_OM3`, and the MUB-triple Haagerup slice as immediate corollaries. | `exact` | `verify_mub3_global.py` + `certs/cert_mub3_c6_global.json.gz` (`9.39 MiB`) |
| **Thm C5-dSO3 (5D standalone)** | Direct proof that `W(A_0, A_1, A_2, diag(1, e^{ia}, e^{ib}) O) = ∅` for *any* MUB triple, all `(a, b) ∈ ℝ^2`, all `O ∈ O(3)`. `X=542`, `H=0`, `D=39,026` (`34,588` unique), `S=39,567`, `max_d=18`. | `exact` | `verify_mub3_global.py` + `certs/cert_mub3_c5_global.json.gz` (`6.04 MiB`) |
| **Thm B-R6 (6D local)** | Single-moving-basis `{M_0, M_1, M_2, B_3}` around `M_3`: **`ρ_{B3} = 13/100 = 0.1300`** (`2.031×` R5's `8/125 = 0.0640` → **`70.2×` larger 6D ball volume!**), unaligned projector radius **`d_{0,B3} = 1059/10000 = 0.1059`** (`2.029×` R5's `0.0522`). Cubic dual `M_3` + self-consistent `M_4` shift + `105×105` SOS + deg-6 Sturm over `ℚ`. | `exact` | `verify_hesse_b3_wide.py` + `certs/cert_b3_g14_sos.json.gz` (`19,715 B`) |
| **Thm A-R6 (24D local)** | Full projective Procrustes rigidity around Hesse: **`ρ_A = 53/1000 = 0.0530`** (`+15.2%` vs R5 `0.0460`, `k_ratio <= 0.9949 < 1`), **`d_{0,A} = 27/1250 = 0.0216`** (`+15.5%` vs `0.0187`), `r_{single,A} = 53/2000 = 0.0265`. | `exact` | `verify_hesse_b3_wide.py` |
| **Thm P-R6 (POVM local)** | All-outcome, all-rank, **weight-free (`w_min = 0`)** non-projective clustered POVMs around Hesse: exact rational **`c_split = 27/4 = 6.7500`** (`+30.5%` vs R5 `5.1742`), `96/96` Weyl-block mean-shift cancellations, **`δ_0 = 7/4000 = 0.00175`** (**`2.652×` R5's `33/50000 = 0.00066`!**), fixed-Hesse linear cusp **`c_lin = 1/32 = 0.031250`**, `c_quad = 1.6164`. | `exact` | `verify_hesse_b3_wide.py` |
| **Thm R-Cabello (3D/4D real)** | **True optimal Cabello basis** `O_Cabello = (1/3)[[1,-2,-2],[2,-1,2],[2,2,-1]]` (`∑ O_{ij}^4 == 11/9 ≠ 4/3`): `W = ∅` globally for `R3_cabello_cyc` (`449` D), `R3_cabello_d1` (`580` D), `R4_cabello_mul` (`2,176` D), `R4_cabello_rz` (`18,232` D) — `21,437` exact D-leaves (`21,278` unique). | `exact` | `verify_real_cabello.py` + `certs/cert_real_cabello_global.json.gz` (`2.44 MiB`) |
| **Thm R5-zy (stretch 5D real)** | Full 5D zero-shared-ray real family `{I_3, R_z(θ) R_y(φ), O, D_1 O}` for all `θ, φ ∈ ℝ`, all `O ∈ O(3)`: `W = ∅` globally. Exact 3-var affine-4 evaluator, `X=334`, `D=29,858` (`29,419` unique), `S=30,191`, `max_d=19`. | `exact` | `verify_real_cabello.py` + `certs/cert_real_r5_zy.json.gz` (`3.42 MiB`) |
| **High-outcome / SIC-9 / rank-2 POVM hunt** | 48/48 (`100%`) strict-valid Stinespring restarts (`[3,3,3,{7,8,9}]`, `[4,4,4,9]`, `w_min=0.05`, `ov_max=0.90`, `max_comp_err <= 2.98e-15`): **`0` viable** (`min tau_lb = 0.058571` in `H3_free9`). Plus Zauner WH-SIC-9 7-pt sweep, 4×WH-SIC-9 `[9,9,9,9]` rigorous lower bounds, and rank-2/rank-3 mixture controls. | `negative search` | `results/povm_sic_search_r6.json` (`76,994 B`) |

---

## 1. Widened Local Quantitative Rigidity Around Hesse (`exact`)

All three theorems are independently verified in exact `ℚ(√3)` / `ℚ(√3)[i]` and directed-rounding integer-interval arithmetic inside `verify_hesse_b3_wide.py` (stock Python 3.9.6 stdlib, zero floats in proof steps, `14/14` hostile negative controls rejected + exact rational Cayley unitary 9-term remainder positive control, `~31.2 s` replay). Valid for **all** complex two-qutrit states `G` (pure or mixed, including rank-deficient) and **all** finite collections of complex opposing Bob POVMs.

### 1.1 Round 5 vs. Round 6 Quantitative Comparison (`exact`)

| Theorem / Quantity | Round 5 (`exact`) | Round 6 (`exact`) | Improvement |
|---|---|---|---|
| **Thm B-R6** `ρ_{B3}` (6D `{M_0,M_1,M_2,B_3}`) | `8/125 = 0.0640` | **`13/100 = 0.1300`** | **`2.031×`** (`70.2×` 6D ball volume) |
| **Cor B1-R6** `d_{0,B3}` (unaligned projector) | `261/5000 = 0.0522` | **`1059/10000 = 0.1059`** | **`2.029×`** |
| **Thm A-R6** `ρ_A` (24D Procrustes) | `23/500 = 0.0460` | **`53/1000 = 0.0530`** | **`+15.2%`** (`k_ratio <= 0.9949 < 1`) |
| **Cor A1-R6** `d_{0,A}` (unaligned projector) | `187/10000 = 0.0187` | **`27/1250 = 0.0216`** | **`+15.5%`** |
| **Cor A2-R6** `r_{single,A}` (single-basis Frob) | `23/1000 = 0.0230` | **`53/2000 = 0.0265`** | **`+15.2%`** |
| **Thm P-R6** `c_split` (all 12 Hesse rays) | `> 5.1742` | **`27/4 = 6.7500`** (exact rational!) | **`+30.5%`** |
| **Thm P-R6** `δ_0` (`w_min = 0` clustered POVMs) | `33/50000 = 0.00066` | **`7/4000 = 0.00175`** | **`2.652×`** |
| **Cor P-split** `c_lin` (`‖H_0‖_F = 2` scaling) | `0.023955` | **`1/32 = 0.031250`** (exact rational!) | **`+30.5%`** |
| **Cor P-split** `c_quad` (`‖H_0‖_F = 2` scaling) | `10.5837` | **`1.6164`** | **`6.5×` tighter** |

### 1.2 Proof Architecture Summary
- **Theorem B-R6 (`ρ_{B3} = 13/100`, `d_{0,B3} = 1059/10000`):** Constructs the exact cubic dual perturbation `H_g^{(3)}(K_3) = U_g (H_0 + M_1 + M_2 + M_3) U_g^*` around the 72-element Clifford orbit of Hesse duals plus a self-consistent 4th-order slot-weighted safety shift `M_4 = M_from_t(RW_x d_{4,x}) r^4` evaluated using exact `ℚ(√3)` matrix elements of `M_from_t` (`tr4`: `slot0 = 9.4390`, `slot1 = 27.2880`), placing `H_g^{(4)} ∈ K(w_g(B'_3))^*` exactly. Exploits exact 72-orbit cancellations verified over `ℚ(√3)`:
  - `∑_g ℓ_g == 0`, `∑_g M_{1,g} == 0`, `∑_g Q_{trM2, g} == 30 I_6` (orbit average `(5/12) I_6`), and `∑_g Tr(M_{3,g}) == 0` across all 56 symmetric cubic monomials in `K_3 ∈ ℝ^6`.
  - Exact `21×21` `Sym^2(ℝ^6)` cubic remainder bounds on all 4 slots, `48×48` `M_1`-coupling `<= 49/4 = 12.25`, and `21×21` `M_2^0`-coupling `<= 26` (isotropic shift `α_{m2} = 172/5`).
  - Exact `105×105` integer quartic SOS certificate (`certs/cert_b3_g14_sos.json.gz`, `19,715 B`, built by `build_b3_sos_cert.py` with `q_scale = 10^6`, `c = (464/25, 18317/1000, 3981/1000)`, all `2,380` degree-4 monomials checked in directed-rounding integer intervals, `‖R‖_F <= 2.653e-05`, `Q / q_scale - ‖R‖_F I_{105} > 0` via exact directed-rounding integer-interval `LDL^T`) proving the `ℓ_4`-Hölder lower bound `‖ℓ‖_1 >= ‖ℓ‖_2^3 / ‖ℓ‖_4^2` on `G_14` (`L_{14}^T L_{14} = diag(18 I_8, 9 I_6)`).
  - Exact **Sturm's theorem over `ℚ`** verifying strict positivity of the resulting degree-6 univariate polynomial `P(x) > 0` on `[0, ∞)` (`beta = (15.1418, 6.5959)`). *(Sharpness bracket `numerical`/exact check: `13/100` passes, `132/1000` fails Sturm.)*
  - Corollary B1-R6 follows from `3 d_{0,B3}^2 <= ρ_{B3}^2 (2 - d_{0,B3}^2 / 2)` for `d_{0,B3} = 1059/10000`.
- **Theorem A-R6 (`ρ_A = 53/1000`, `d_{0,A} = 27/1250`, `r_{single,A} = 53/2000`):** Tightens the 24D full projective Procrustes analysis (`C_err == 0`, `L_D^T L_D = 36 I_8`, `L_K^T L_K = 27 I_{16}`, `L_D^T L_K = 0`, 8 Weyl-block averages) with sharper exact 32D seed bounds, reaching `k_ratio <= 0.9949 < 1` at `53/1000` (`54/1000` fails).
- **Theorem P-R6 (`δ_0 = 7/4000 = 0.00175`, all outcomes, all ranks `1,2,3`, `w_min = 0`):** Upgrades Round 5's split-ray constant to the exact rational **`c_split = 27/4`** via the exact `10×10` `Sym^2(ℝ^4)` identity `G_4 - (1/2) S_4 <= 2 I_{10}` verified across **all 12 Hesse rays** (`((9/2)^3 / 2)^{1/2} = 27/4`), establishes exact per-Weyl-block mean-shift cancellation `∑_{g ∈ B, w_g[x] == j} c_{g,x} == 0` across all `8 × 12 = 96` (block, ray) pairs, and executes an exact monotone homogeneous-degree-`>=2` box contraction `v_{t+1} = min(v_t, F(v_t))` over `Fraction`, contracting at step `5` (`λ <= 0.9551 < 1`). Any viable clustered POVM with every nonzero spectral component within Frobenius projector distance `δ_0 = 7/4000` of a Hesse projector must have `G = I_3/3` and every effect a positive scalar multiple of a single `U |b_{x,j}⟩⟨b_{x,j}| U^*` (no rank `>= 2` effects viable). Fixed-Hesse single-ray split cusp gives exact `c_lin = (27/4)/216 = 1/32 = 0.031250` (`1/64 = 0.015625` in `‖H‖_F = 1` scaling) and `c_quad = 1.6164`.

---

## 2. LANDMARK Theorem C6-U3 (Full 6D MUB-Triple Completion) & Theorem C5-dSO3 (`exact`)

Independently verified by `verify_mub3_global.py` (stock Python 3.9.6 stdlib, zero shared imports, zero floats in proof steps, `21/21` hostile negative controls rejected, `~15.8 s` total replay for both `C5_d_SO3` and `C6_U3`).

### 2.1 Exact Algebraic Foundations & Single Nonsingular 6D Chart
1. **Lemma MUB3 (5-line MUB-triple uniqueness, verified over `ℤ[√3][i]`):** Every triple `{A_0, A_1, A_2}` of mutually unbiased orthonormal bases in `ℂ^3` is unitarily or antiunitarily equivalent to `{M_0 = I_3, M_1 = F_0, M_2 = diag(1, 1, ω) F_0}` (`ω = (-1 + i√3)/2`). Antiunitary equivalence preserves viability `W` (sending `G -> G^T` and `M_b -> M_b^T`). Also verifies nonexistence of `3×3` real Hadamard matrices.
2. **Exact stabilizer enumeration (`|Stab({M_0, M_1, M_2})| = 108`):** Full BFS over `{X, Z, F_0^2, T_3 = F_0 P^{-1}, P ⋅ conj}` (`P = diag(1, 1, ω)`) verifies exact order `108` (`54` unitary + `54` antiunitary), fixes the 4th Hesse MUB `M_3` as an unordered basis, acts **transitively on all 9 rays** of `{M_0, M_1, M_2}`, and has point stabilizer `Stab_{108}(e_0) = ⟨Z, F_0^2, P ⋅ conj⟩` of order `12`.
3. **Single nonsingular rational 6D chart covering ALL `B_3 ∈ U(3) / (U(1)^3 ⋊ S_3)`:**
   - By transitivity of `Stab_{108}` and column relabeling of `B_3`, place the global maximum overlap `max_{r ∈ 9 rays, k ∈ {0,1,2}} |⟨r|v̂_k⟩|^2` at `(r = e_0, k = 0)`. Hence `|v_{0,0}| >= |v_{0,1}|, |v_{0,2}|`, so `v_{0,0} ≠ 0`; rescale to `v_0 = (1, z_1, z_2)` with `r_1 = |z_1|^2 <= 1`, `r_2 = |z_2|^2 <= 1`, `N = 1 + r_1 + r_2 ∈ [1, 3]`.
   - Under `Stab_{108}(e_0)`: `F_0^2` swaps `z_1 ↔ z_2` (`r_2 <= r_1 <= 1`); `Z` rotates `arg(z_1)` by `+2π/3` and `P ⋅ conj` maps `(1, z_1, z_2) ↦ (1, z_1^*, ω z_2^*)` (flipping `arg(z_1) ↦ -arg(z_1)` while preserving `r_2`), reducing `arg(z_1) ∈ [0, π/3]`, i.e., `a_1 ∈ [0, 1]`, `b_1 ∈ [0, √3/2] ⊂ [0, 28/32]` (`3/4 < (28/32)^2 = 49/64`), and `b_1^2 <= 3 a_1^2`.
   - The orthogonal basis `u_a = (-z_1^*, 1, 0)` (`‖u_a‖^2 = 1 + r_1 >= 1`), `u_b = (-z_2^*, -z_1 z_2^*, 1 + r_1)` (`‖u_b‖^2 = (1 + r_1) N >= 1`) spans `v_0^⊥` **everywhere with zero singularity**. Every orthonormal pair in `v_0^⊥` is represented up to phases and swapping by `v_1 = u_a + ζ u_b`, `v_2 = -ζ^* N u_a + u_b` (`ζ = c + i d ∈ ℂ`), with norms `n_1 = (1 + r_1)(1 + |ζ|^2 N)` and `n_2 = N n_1`. Swapping `v_1 ↔ v_2` sends `ζ ↦ -1/(N ζ^*)` (including `∞ ↔ 0`), reducing to **`|ζ|^2 N <= 1`** (hence `c, d ∈ [-1, 1]`).
   - All orthogonality and norm identities are verified over `ℚ[i]`. Both isolated `M_3` representatives inside the reduced domain (`z_1 = 1, z_2 = ω^2, ζ = ±(1/2 - i√3/6)`, where `|ζ|^2 N = 1`) are verified explicitly over `ℤ[√3][i]`.
   - Maximality of `|⟨e_0|v̂_0⟩|^2 = 1/N` over all 9 rays validates the exact `X`-skip predicates `v0_3..v0_8`, `v1_0..v1_8`, `v2_0..v2_8` (using `n_2 = N n_1` cancellation on `v_2`).
4. **Standalone `C5_d_SO3` symmetry reduction (`diag(1, e^{ia}, e^{ib}) O`, `O ∈ O(3)`):** Left factors `diag(1, -1, 1)` and `diag(1, 1, -1)` are absorbed into `O ∈ O(3)`, making both `a, b` `π`-periodic (`u_b = tan(b/2) ∈ [-1, 1]`). `Z` shifts `a` by `2π/3 ≡ -π/3 (mod π)` and antiunitary `P ⋅ conj` (with real `O`) sends `a ↦ -a`, reducing `a ∈ [0, π/6]`, so `u_a = tan(a/2) ∈ [0, 2 - √3] ⊂ [0, 9/32]` (`(55/32)^2 = 3025/1024 < 3`). Right `O_{24}` puts `O` in the exact `2O` Voronoi cell `O(1, x, y, z)` on `[-7/16, 7/16]^3 = [-14/32, 14/32]^3`, `|x|+|y|+|z| <= 1` (`(23/16)^2 = 529/256 > 2`).
5. **Exact 44-bit bitshift-directed integer affine arithmetic (`AFFINE-32` / `AFFINE-64`):** On `C6_U3`, raw centered intervals suffer `~5×` bloat on `v_2` (`~125×` 6D box blowup). Exact 1st-order affine forms `(c, g_0..g_5, err)` at fixed-point scale `2^{44}` with floor-truncation error `+7` per multiply/square, exact 32-corner (antipodal symmetry on `[-1,1]^6`) / 64-corner (`H`-leaves) convex Euclidean norm maxima, orthogonal projection contraction `‖P_{v_c^⊥} e‖_2 <= ‖e‖_2`, explicit triangle-inequality floor-rounding slack `+15` (`√(6 ⋅ 6^2) = √216 < 15`), and Hermitian Gershgorin shift `+3` (`2√2 < 3`) yield tight, 100% float-free S-lemma matrices `S_fp <= (v̂_c v̂_c^* - r^2 I_3) 2^{44}` and exact `H`-leaf bounds `∑_{k=0}^2 2 s_k^2 / (2 - s_k^2) <= (13/100)^2` connecting directly into Theorem B-R6. Fixed `x ∈ {0, 1, 2}` checks run over exact `ℤ[√3][i]` via pre-expanded sparse `2×2` projection tables.

### 2.2 Verified Global Complex Certificates (`exact`)

| Family | Dim | Root Box (`den=32`) | `X` | `H` | `D` | Unique `D` | Used `D` | `S` | `max_d` | Cert Size | Verdict |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`C5_d_SO3`** | 5 | `[0,9]×[-32,32]×[-14,14]^3` | `542` | `0` | `39,026` | `34,588` | `34,588` | `39,567` | `18` | `6,328,278 B` (`6.04 MiB`) | **`W = ∅`** everywhere |
| **`C6_U3`** | 6 | `[0,32]×[0,28]×[-32,32]^4` | `24,793` | `663` | `51,223` | `49,616` | `49,616` | `76,678` | `35` | `9,844,858 B` (`9.39 MiB`) | **Unique `B_3 ~ M_3`, `W = {I_3/3}`** |

**Immediate 1-line corollaries of Theorem C6-U3 (`exact`):**
- **`C5_d_OM3`** (`{A_0, A_1, A_2, diag(1, e^{ia}, e^{ib}) O M_3}`, all `a, b ∈ ℝ, O ∈ O(3)`): unique viable point `diag(1, e^{ia}, e^{ib}) O M_3 ~ M_3` at `G = I_3/3`.
- **`C5_d_SO3`** (independently certified above too), Round 5's `C4_dsym_SO3` & `C3_OM3`, and the 2-parameter MUB-triple slice of Haagerup's complex Hadamard family (since every `B_3 ∈ U(3)` is covered unconditionally).

### 2.3 Pre-Run 6D Affine-32 Pilot vs. Actual Full Run (`results/mub3_6d_pilot.json`, `numerical` estimate vs. `exact` cert)
Pre-split at `pre_depth = 12` gave `x_top = 728` top-level skips and `2,080` surviving jobs (`2,064` far + `16` near `M_3`). The logged stratified sample (`20` far + `4` near jobs, `max_leaves_cap = 8000`, **`0/24` aborts**) accurately predicted tractability:

| Metric | Pilot Projection (`results/mub3_6d_pilot.json`) | Actual Full `C6_U3` Build / Replay |
|---|---:|---:|
| Aborted jobs | `0` (`far_aborted=0, near_aborted=0`) | **`0 / 2,080`** |
| `D`-leaves | `37,087.2` (`mean_far=12.55, mean_near=699.0`) | **`51,223`** (`49,616` unique) |
| `H`-leaves | `588.0` (`mean_near=36.75`) | **`663`** |
| `X`-skips | `26,861.6` (`mean_far=10.65, mean_near=259.5`) | **`24,793`** |
| 6-core offline build wall time | `207.85 s` | **`329.9 s`** |
| Stock Python 3.9 stdlib replay | `6.68 s` (est.) | **`~11–13 s`** (`15.79 s` combined w/ `C5_d_SO3` + `21` neg ctrls) |

*(Untrusted generator note: `slem_cache.c` is an optional C helper used strictly offline during certificate discovery by `build_mub3_global_cert.py`. **No compiled `.so` binary is shipped**, and `verify_mub3_global.py` never imports or invokes any C code or external library.)*

---

## 3. True `O_Cabello` Real 3D/4D & Full 5D Real `R5_zy` Global Rigidity (`exact`)

Independently verified by `verify_real_cabello.py` (stock Python 3.9.6 stdlib, pure exact integer bitshift intervals at scale `2^{36}`, zero floats, zero `√`, zero trig, `16/16` hostile negative controls rejected, **`5.12 s`** total replay for all 5 families). Because a real symmetric `3×3` matrix with positive leading principal minors is Hermitian positive definite over **`ℂ^3`**, every certificate rules out **`W = ∅` over ALL complex two-qutrit states `G`** (pure or mixed, including rank-deficient) and **ALL finite complex Bob POVMs**.

### 3.1 Exact Basis Identity & Symmetry Reductions
- **True optimal Cabello matrix** (distinct from Round 5's Helmert/trigonal basis `O_trig` with `∑ O_{ij}^4 = 4/3`):
  $$O_{\mathrm{Cabello}} = \frac{1}{3}\begin{pmatrix} 1 & -2 & -2 \\ 2 & -1 & 2 \\ 2 & 2 & -1 \end{pmatrix}, \qquad O_{\mathrm{Cabello}}^T O_{\mathrm{Cabello}} = I_3, \quad \det(O_{\mathrm{Cabello}}) = -1, \quad \sum_{i,j=0}^2 O_{\mathrm{Cabello},ij}^4 = \frac{11}{9} \ne \frac{4}{3}.$$
  Every identity above (including `o_cabello_3` in every family JSON record) is explicitly asserted over `ℚ`.
- **Exact `2O` quotient for `O ∈ O(3)`:** Negating `O` enforces `det(O) = +1`; enumerating all `24` signed permutation matrices `T ∈ O_{24}` (`det = +1`) and verifying `(L O) T = L (O T)` reduces `O` to the Voronoi cell `O(1, x, y, z)` on `[-7/16, 7/16]^3`, `|x|+|y|+|z| <= 1` (`(1 + 7/16)^2 = 529/256 > 2`).
- **Angle reductions (all polynomial identities verified over `ℚ`):**
  - `R4_cabello_mul = {I_3, R_z(θ), O, O_Cabello O}`: `R_z(θ + π/2) = R_z(θ) R_z(π/2)` permutes/flips columns of `B_1` ⇒ `θ ∈ [0, π/2]`, `u = tan(θ/2) ∈ [0, 1]`. Note `B_0 = I_3` and `B_1 = R_z(θ)` share `e_2 = (0,0,1)` (`11` distinct rays generically, explicitly asserted).
  - `R4_cabello_rz = {I_3, R_z(θ) O_Cabello, O, D_1 O}`: left-multiplying by `D_3 = diag(-1,-1,1)` shifts `θ ↦ θ + π` (`D_3` commutes with `D_1`) ⇒ `θ ∈ [-π/2, π/2]`, **`u ∈ [-1, 1]`** (NOT folded to `[0, 1]`, because `D_1`/`D_2` do **not** preserve the unordered rays of `O_Cabello` — explicitly asserted!).
  - **`R5_zy = {I_3, R_z(θ) R_y(φ), O, D_1 O}` (stretch 5D):** Right `R_y(π/2)` reduces `φ ∈ [0, π/2]` (`v = tan(φ/2) ∈ [0, 1]`); left `D_3` shifts `θ ↦ θ + π` to `[-π/2, π/2]`; left `D_2 = diag(1,-1,1)` commutes with `D_1` and satisfies `D_2 R_z(θ) R_y(φ) = R_z(-θ) R_y(φ) D_2`, folding `θ ∈ [0, π/2]` (`u = tan(θ/2) ∈ [0, 1]`). Verified with exact 3-var integer 1st-order affine arithmetic (`+4` multiply/square floor bound, exact 4-corner convex max, orthogonal-projection contraction, triangle-inequality floor slack `+6` since `√(3 ⋅ 3^2) = √27 < 6`, real symmetric Gershgorin shift `+2`, plus exact `Fraction` corner self-test).

### 3.2 Verified Global Real Certificates (`exact`)

| Family | Dim | Definition (all `θ, φ ∈ ℝ`, all `O ∈ O(3)`) | Root Box (`den=16`) | `X` | `D` | Unique `D` | `S` | `max_d` | Generic Shared Rays |
|---|---:|---|---|---:|---:|---:|---:|---:|---|
| `R3_cabello_cyc` | 3 | `{I_3, O_Cabello, O, C_3 O}` (reflection-free) | `[-7,7]^3` | `2` | `449` | `449` | `450` | `11` | **0** (`12` distinct) |
| `R3_cabello_d1` | 3 | `{I_3, O_Cabello, O, D_1 O}` | `[-7,7]^3` | `4` | `580` | `575` | `583` | `11` | **0** (`12` distinct) |
| `R4_cabello_mul` | 4 | `{I_3, R_z(θ), O, O_Cabello O}` | `[0,16]×[-7,7]^3` | `17` | `2,176` | `2,125` | `2,192` | `15` | `1` (`e_2` in `B_0, B_1`) |
| `R4_cabello_rz` | 4 | `{I_3, R_z(θ) O_Cabello, O, D_1 O}` | `[-16,16]×[-7,7]^3` | `216` | `18,232` | `18,129` | `18,447` | `18` | **0** (`12` distinct) |
| **`R5_zy` *(stretch)*** | **5** | `{I_3, R_z(θ) R_y(φ), O, D_1 O}` | `[0,16]^2×[-7,7]^3` | `334` | `29,858` | `29,419` | `30,191` | `19` | **0** (`12` distinct) |
| **Core 4 subtotal** | 3–4 | `certs/cert_real_cabello_global.json.gz` (`2,554,011 B` / `2.44 MiB`) | — | `239` | `21,437` | `21,278` | `21,672` | `18` | — |
| **All 5 total** | 3–5 | `+ certs/cert_real_r5_zy.json.gz` (`3,581,526 B` / `3.42 MiB`) | — | **`573`** | **`51,295`** | **`50,697`** | **`51,863`** | **`19`** | **`W = ∅` everywhere** |

*(In all 5 families, `used_certs == unique_certs` — zero unused dual certificates.)*

---

## 4. Higher-Outcome, SIC-9, and Rank-2 Non-Projective POVM Search (`negative search`)

Archived verbatim in `results/povm_sic_search_r6.json` (`76,994 B`, generated by `povm_sic_search_r6.py`, `elapsed_s = 90.04 s`), minimizing the exact Frobenius cone-distance infeasibility `τ_F(A) = min_{G >= 0, Tr G = 1} max_w max_{H ∈ K(w)^*, ‖H‖_F <= 1} (-Tr(H G))` via analytic Danskin–Stinespring Riemannian subgradient with strict `0`-slack guards (`w_min = 0.05`, `ov_max = 0.90`).

- **Smooth analytic gradient check (`[3,3,3,7]`, `tau0_word = 0.23174338`):** `analytic = -0.0523037447`, `fd = -0.0523037355`, **`rel_err = 1.76239e-07`**.
- **Hesse 4-MUB positive control (`81` words):** `tau_lb = 0.0`, `tau_ub = 1.897e-11`, `g_eigs = [1/3, 1/3, 1/3]`.

### 4.1 Stinespring Search Families (`48/48` Strict-Valid, `0` Viable Found)

| Family | Outcomes | Words | Restarts (`strict`) | Best Seed | `best tau_lb` | `best tau_ub` | `min_w` | `max_ov` | `max tau_lb` | `max_comp_err` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `H3_free7` | `[3,3,3,7]` | `189` | `6 / 6` | `6004` | `0.061698` | `0.061700` | `0.15408` | `0.85113` | `0.068232` | `1.70e-15` |
| `C_3337_free` | `[3,3,3,7]` | `189` | `6 / 6` | `6009` | `0.069795` | `0.069796` | `0.38029` | `0.73338` | `0.089392` | `2.25e-15` |
| `H3_free8` | `[3,3,3,8]` | `216` | `6 / 6` | `6012` | `0.064993` | `0.064994` | `0.16733` | `0.73518` | `0.074562` | `1.97e-15` |
| `H3_sic9_rot` | `[3,3,3,9]` | `243` | `6 / 6` | `6020` | `0.065022` | `0.065022` | `0.31619` | `0.56174` | `0.067383` | `1.18e-15` |
| `H3_free9` | `[3,3,3,9]` | `243` | `6 / 6` | `6028` | **`0.058571`** | `0.058572` | `0.12926` | `0.88537` | `0.073229` | `1.59e-15` |
| `C_3339_nearH` | `[3,3,3,9]` | `243` | `6 / 6` | `6032` | `0.064825` | `0.064828` | `0.25420` | `0.62938` | `0.069524` | `2.08e-15` |
| `C_3339_free` | `[3,3,3,9]` | `243` | `6 / 6` | `6037` | `0.073346` | `0.073350` | `0.12579` | `0.85492` | `0.085130` | `2.98e-15` |
| `C_4449_tet_sic9` | `[4,4,4,9]` | `576` | `6 / 6` | `6044` | `0.102151` | `0.102151` | `0.26689` | `0.67738` | `0.120603` | `1.99e-15` |

### 4.2 Zauner WH-SIC-9 Sweep, 4×WH-SIC-9 `[9,9,9,9]`, and Rank-2/Rank-3 Controls
- **Zauner WH-SIC-9 7-point sweep vs. `{M_0, M_1, M_2}` (`243` words, `g_eigs = [1/3, 1/3, 1/3]`):** `phi ∈ {0.000000, 0.174533, 0.349066, 0.523599, 0.698132, 0.872665, 1.047198}` gives `tau_lb = {0.077212, 0.076476, 0.074223, 0.070335, 0.065971, 0.065970, 0.065971}` (`tau_ub = {0.077213, 0.076476, 0.074224, 0.070335, 0.065971, 0.065971, 0.065971}`; solver-tolerance inversion `tau_lb - tau_ub <= 1.3e-8` at `phi = 0.698132, 1.047198`).
- **Four random unitarily rotated WH-SIC-9 POVMs `[9,9,9,9]` (`6,561` words; rigorous active-subset lower bounds, `full_sweep = false`):**
  - `seed=0` (`249/6561` words): `tau_lb_rigorous = 0.157908`
  - `seed=1` (`244/6561` words): `tau_lb_rigorous = 0.168033`
  - `seed=2` (`247/6561` words): `tau_lb_rigorous = 0.156872`
  - `seed=3` (`246/6561` words): `tau_lb_rigorous = 0.149983`
- **Rank-2 and rank-3 non-projective mixtures vs. `{M_0, M_1, M_2}`:**
  - `hesse3_plus_m3_rank2_comp_3` (`[3,3,3,3]`, `rk=[2,2,2]`, `81` w), `hesse3_plus_sic9_rank2_comp_9` (`[3,3,3,9]`, `rk=[2]*9`, `243` w), `hesse3_plus_tet4_rank2_comp_4` (`[3,3,3,4]`, `rk=[2]*4`, `108` w), `hesse3_plus_depolarized_rk3` (`[3,3,3,3]`, `rk=[3,3,3]`, `81` w): all **`tau_lb = 0.149071`**, **`tau_ub = 0.149071`** (`= 1/√45 = 0.149071198500`, solver tol `<= 2.7e-8`, `g_eigs = [1/3, 1/3, 1/3]`).
  - `hesse3_plus_m3_coarse_2` (`[3,3,3,2]`, `rk=[2,1]`, `54` w) and `hesse3_plus_m3_partial_rk2_4` (`[3,3,3,4]`, `rk=[1,1,2,1]`, `108` w): both **`tau_lb = 0.068783`**, **`tau_ub = 0.068783`** (`g_eigs ≈ [0.288451, 0.288451, 0.423098]`).
  - `hesse3_plus_rand_partial_rk2_4_x8` (`[3,3,3,4]`, `rk=[1,1,2,1]`, `8` random trials): `min_tau_lb = 0.089549`, `max_tau_lb = 0.128567`.

---

## 5. Self-Audit Fix & Hostile Negative Controls (`51 / 51`)

During manual line-by-line pre-handoff audit of the integer affine evaluators, we caught and fixed a subtle triangle-inequality ordering on the orthogonal-projection floor-truncation error (`‖u‖_2 + ‖w‖_2` vs. `‖u + w‖_2`): moved the projection truncation error **outside** `_isqrt_ceil(e2)` in both `verify_real_cabello.py` (`+6`, since `√27 < 6`) and `verify_mub3_global.py` (`+15`, since `√216 < 15`), and re-verified all certificates cleanly (`0` failing leaves).

- **`verify_hesse_b3_wide.py` (`14/14`):** `NC1` bad SOS `kind` tag, `NC2` extra SOS key, `NC3` `bool` injection in `q_upper`, `NC4` shrunk `ckk_num` (`-50`), `NC5` non-PD `q_upper` diagonal (`-10^8`), `NC6` zero `q_scale`, `NC7` over-optimistic `ρ_{B3} = 0.135`, `NC8` over-optimistic `d_{0,B3} = 0.110`, `NC9` over-tight `M_{48}^T M_{48} <= 12`, `NC10` over-optimistic `ρ_A = 0.060`, `NC11` over-tight split-ray `G_4 <= 19/10`, `NC12` over-optimistic `δ_0 = 0.003`, `NC13` Sturm double root `(x - 1/2)^2`, `NC14` Sturm negative dip `(x - 1/2)^2 - 1/10000`.
- **`verify_real_cabello.py` (`16/16`):** `NC1` key/tag swap, `NC2` unexpected extra bundle key, `NC3` missing required core family, `NC4` tampered `o_cabello_3` entry, `NC5` shrunk root box, `NC6` `bool` `λ`, `NC7` `bool` word `t`, `NC8` negative `λ`, `NC9` duplicate word `t`, `NC10` out-of-range `t = 81`, `NC11` invalid root `oct` skip, `NC12` unknown `X` reason, `NC13` broken `-∑ H_t > 0`, `NC14` broken S-lemma PD, `NC15` `float` injection in `h6`, `NC16` extra record key.
- **`verify_mub3_global.py` (`21/21`):** `NC1` key/tag swap, `NC2` unknown outer key, `NC3` extra record key, `NC4` inflated `rho_b3` (`14/100`), `NC5` shrunk root box, `NC6` `bool` `λ`, `NC7` `bool` word `t`, `NC8` negative `λ`, `NC9` duplicate word `t`, `NC10` out-of-range `t = 81`, `NC11` broken `-∑ H_t > 0`, `NC12` broken fixed `x ∈ {0,1,2}` `2×2` Hermitian PD over `ℤ[√3][i]`, `NC13` `float` injection in `h9`, `NC14` single `D`-cert claimed on full root, `NC15a` invalid root `X`-skip, `NC15b` bogus `X` tag, `NC16` `H`-leaf forbidden on `C5_d_SO3`, `NC17` non-permutation `H`-leaf `[0,0,1]`, `NC18` valid-permutation `H`-leaf outside `ρ_{B3} = 13/100`, `NC19` invalid `v0_3` maximality `X`-skip on full `C6_U3` root, `NC20` invalid `v1_0` maximality `X`-skip on full `C6_U3` root.

---

## 6. File Manifest (`round6/rigidity4/`, checksummed in `SHA256SUMS`)

| File | Role | Trusted by Verifier? |
|---|---|---|
| `verify_all.sh` | One-command sandboxed replay (clean-tree, `SHA256SUMS`, `-O` rejection, all 3 exact verifiers) | Orchestrator |
| `verify_hesse_b3_wide.py` | Standalone exact verifier for Thms B-R6, A-R6, P-R6 (`14` neg ctrls) | **YES** (stdlib only) |
| `verify_real_cabello.py` | Standalone exact verifier for true `O_Cabello` 3D/4D + 5D `R5_zy` (`16` neg ctrls) | **YES** (stdlib only) |
| `verify_mub3_global.py` | Standalone exact verifier for 5D `C5_d_SO3` + full 6D `C6_U3` (`21` neg ctrls) | **YES** (stdlib only) |
| `certs/cert_b3_g14_sos.json.gz` | `105×105` exact integer quartic SOS cert (`19,715 B`) | Input data (checked) |
| `certs/cert_real_cabello_global.json.gz` | Exact S-lemma trees for 4 true `O_Cabello` families (`2,554,011 B`) | Input data (checked) |
| `certs/cert_real_r5_zy.json.gz` | Exact S-lemma tree for 5D real `R5_zy` (`3,581,526 B`) | Input data (checked) |
| `certs/cert_mub3_c5_global.json.gz` | Exact S-lemma tree for 5D `C5_d_SO3` (`6,328,278 B`) | Input data (checked) |
| `certs/cert_mub3_c6_global.json.gz` | Exact S-lemma + `H`-leaf tree for full 6D `C6_U3` (`9,844,858 B`) | Input data (checked) |
| `results/mub3_6d_pilot.json` | Logged 24-job 6D affine-32 pilot receipt (`5,186 B`) | Receipt (`numerical`) |
| `results/povm_sic_search_r6.json` | Logged 48-restart high-outcome / SIC-9 / rank-2 receipt (`76,994 B`) | Receipt (`negative search`) |
| `build_b3_sos_cert.py` | Offline Clarabel generator for `cert_b3_g14_sos.json.gz` | No (untrusted) |
| `build_real_cabello_cert.py` | Offline Clarabel generator for `O_Cabello` & `R5_zy` certs | No (untrusted) |
| `build_mub3_global_cert.py` | Offline Clarabel generator for `C5_d_SO3` & `C6_U3` certs | No (untrusted) |
| `slem_cache.c` | Optional offline C cache helper source (no `.so` shipped!) | No (untrusted) |
| `povm_sic_search_r6.py` | Offline Stinespring subgradient POVM search script | No (untrusted) |
| `REPORT.md`, `SHA256SUMS` | This report & complete SHA-256 manifest (every file except `SHA256SUMS`) | Docs / checksums |

---

## 7. Open Problems Remaining
- **Unrestricted global `4×B` uniqueness** over all 18D complex projective quadruples (beyond MUB-triple completion `C6_U3`, the 4D Haagerup Hadamard torus, 3D/4D/5D real families, shared-ray strata, and the local Hesse balls `ρ_A = 0.0530`, `ρ_{B3} = 0.1300`, `δ_0 = 0.00175`) remains **OPEN**.
- **Global 4 real orthonormal bases** over the full 9D quotient `SO(3)^3 / O_{24}` remains **OPEN** (`R5_zy` closes a 5D zero-shared-ray manifold; `4` more angles remain).
- **Non-projective 4-setting uniqueness** (outside `δ_0 = 0.00175` and the shared-ray strata) remains **OPEN** (`0` viable found across all 48 high-outcome/SIC-9 restarts and rank-2/rank-3 controls, `min tau_lb = 0.058571`).
