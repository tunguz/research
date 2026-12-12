# Round 8 Report (`c2_sos`): Higher-Degree Exact `ℂ³` & All-`ℂ^d` Antidistinguishability SOS, Universal `4×B` Marginal Bounds, and Exact Part B Rigidity Geometry & Farkas Barriers

## 1. Executive Summary

We execute Round 8 (`round8/c2_sos/`, PC-1816 Tier 1.2) across **both** Part A (exact 4-state antidistinguishability inequalities & universal two-qutrit `4×B` marginal bounds) and Part B (exact Hesse 81-word boundary geometry, `S₄`-invariant separation search, and exact rational Farkas no-go barriers), verified from scratch over exact `ℤ`, `ℚ`, `ℚ(i, √3)`, and `ℚ[vars]` by **two zero-shared-import standalone stock macOS `/usr/bin/python3 -B` (Python 3.9.6, stdlib-only) verifiers** ([verify_c2_sos_r8.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sos/verify_c2_sos_r8.py) and [verify_c2_sos_r8_indep.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sos/verify_c2_sos_r8_indep.py)).

All **9 new compressed certificates** in `certs/*.json.gz` total **`197,546 bytes` (`0.188395 MiB`, `> 1,326×` under the `250 MiB` budget)**, replayed alongside read-only SHA-256-pinned frozen Round 6 `cert_c2_exact_t1.json.gz` (`63,394 B`, `e8b98c05005976003f97b3a10fc1e5588eff25ddd87a9c0c5ab85f4433acdea8`). Both verifiers reject `-O` and `PYTHONOPTIMIZE=1`, reject duplicate JSON keys and `NaN`/`Infinity`, enforce strict `type(x) is int` and exact dict schemas, and cross-check every matrix-SOS block via **three** independent exact positive-definiteness checks: Gershgorin diagonal-dominance shift + fraction-free integer Bareiss + forward `Fraction` `LDLᵀ` (primary) + **reverse-order** `Fraction` `LDLᵀ` pivoting `n−1 → 0` (independent).

**Headline exact advances (all pure/mixed states on `ℂ³ × ℂ³` — plus `ρ_A` and every pure component on `ℂ³ × ℂ^{d_B}` for arbitrary finite `d_B` — incl. rank-deficient marginals, and all finite-outcome complex Alice & Bob POVMs):**

| Theorem / Result | Label | Statement | Key Metric / Cert |
| :--- | :---: | :--- | :--- |
| **Soundness & stratum closure** (Sec 1) | `exact` | Outcome merging `\|B\| → 4` (6-outcome tie-break `{1,3}→1`), `sr2 ∈ [2/3, 3]`, **8-square all-`ℂ^d` `Thm U1a`**, 3-state CFS + **new self-contained `M₃ = 0` closure** into `v > 0` `H_i(v)`, `Thm U2` `d²/db_k²` & `u₃ = 0` subharmonic Laplacian SOS **strictly restricted to `c_sp ≥ c_sab ≥ 0, c_sr ≥ 0`**, `u₂ = u₃ = 0`, `rank(Ψ) ≤ 2` Naimark lift. | Never invokes `Thm U2` when `-sr2 < 0`! |
| **Thm A1** (`2 sp2 + sr2 ≤ 4`, **all `ℂ^d`**) | `exact` | **Exact sharp (`ε = 0`)** pure-integer 81×81 `S₄ × PT₁₆` Cauchy–Schwarz SOS (`use_dnn = False`, `2` blocks, rank `13`). 1-line corollaries: **Cor A1a** `6 sp2 + 4 sr2 ≤ 15`, **Cor A1b** `sp2 + sr2 ≤ 7/2`. | `422 B` gzip (`6,561` `ℤ` eqs); **`λ₃ > 0.045706519`** (`> 1.54×` R7 in **all `ℂ^d`**!) |
| **Thm A2** (`f_{C2} ≤ 32/27`, **all `ℂ^d`**) | `exact` | **Exact sharp (`ε = 0`)** pure-integer 81×81 Cauchy–Schwarz SOS (`3` blocks, rank `28`). Tightly attained in `ℂ⁴` by `((1,1,1,1)−e_k)/√3`. Sharply closes Round 5 `Thm U1b` (`1.185564 → 32/27 ≈ 1.185185`). | `564 B` gzip (`6,561` `ℤ` eqs) |
| **6 `ℂ³` deg-4 phase-free SOS certs** (Sec 3) | `exact` | `sp2+sab+sr2 ≤ 3751/1000`, `2sp2+sab+sr2 ≤ 4291/1000`, `5sp2+2sab+2sr2 ≤ 9201/1000`, `4sp2+3sab+2sr2 ≤ 9001/1000`, `3sp2+2sab+sr2 ≤ 5251/1000`, `2sp2+2sab+sr2 ≤ 4751/1000` (`50` PD blocks each, `max_shift = 2`, `66–70`-bit LCM) + pinned R6 `f_{C2} ≤ 1` (`40` blocks). | `136,717 B` gzip (`215,040` + `57,344` `ℤ` eqs) |
| **Cor A4** (`6 sp2 + sr2 + 2 t3_re ≤ 8201/1000`) | `exact` | 1-line corollary in `ℂ³` from `cert_d4_522` + exact 12-var `det(G) = 1 − sr2 + 2 t3_re − 2 q4_re + sp2 = 0` + `q4_re ≤ sab`. (`ℂ⁴` hits `232/27 ≈ 8.592593`.) | `λ₃ > 0.047680377` |
| **Thm A3** (`simple ≤ 0`, `ℂ³`) | `exact` | **Exact sharp (`ε = 0`)**: `3 sp2 + sadj − 2 sr2 + 1 ≤ 0`. Elementary 5-line `ℚ[vars]` SOS on `[2/3, 2]` + `Thm A1` on `[2, 3]` (zero rank-1 assumption!). | `Tr(G²) ≤ (6+√15)/21 < 0.470142065` |
| **`pure28, exact31 ≤ 0` on `s ∈ [2/3, 2]`** | `exact` | **Exact sharp (`ε = 0`)** for **all** 4 unit vectors in `ℂ³` (no antidistinguishability needed) via pure polynomial SOS (`det G = 0`, 3-var AM-GM, double CS, `sadj − 4 sab ≥ 0`) + exact Bernstein split `t₀(s) = 1/3 − (s−2/3)/4`. | Tight at tetrahedron `s = 2/3, t = 1/3` |
| **Thm A5s** (`alt34 ≤ 0`, `ℂ³`) | `exact` | **Exact sharp (`ε = 0`)**: `34 sp2 + 13 sadj − 23 sr2 + 12 = pure28 + 2 simple ≤ 0`. 4-line analytic twin-corner SOS (`a₁ ∈ [41/45, 1]`) + 3-case water-filling exact `Fraction` 3D B&B (`6,631` boxes). | `Tr(G²) ≤ (23+√185)/86 < 0.425598495`, `λ₃ > 0.085321019` |
| **Thm A5s2** (`lam53 ≤ 0`, `ℂ³`) | `exact` | **Exact sharp (`ε = 0`)**: `99 sp2 + 38 sadj − 67 sr2 + 35 = 3 pure28 + 5 simple ≤ 0`. Analytic twin-corner (`a₁ ∈ [119/129, 1]`) + 3D B&B (`29,179` boxes). | `Tr(G²) < 0.424323801`, `λ₃ > 0.087040191` |
| **Thm A5** (`pure28 ≤ 2/5`, `ℂ³`) | `exact` | `28 sp2 + 11 sadj − 19 sr2 + 10 ≤ 2/5` (`33,279` boxes on `[2, 3]`, sharp `≤ 0` on `[2/3, 2]`). **New best universal `4×B` state bound!** Strictly subsumes `(i)`, R6 `Thm C2`, and R7 `T5(4)`. | **`Tr(G²) < 0.422611608`**, **`λ₁ < 0.577298187`**, **`λ₃ > 0.089368479`** (**`> 3.015×` R7!**), **`s₃/s₁ > 0.435556948`** |
| **Thm A5e & Thm A6** (`ℂ³`) | `exact` | `exact31_noS = 31 sp2 + 12 sadj − 21 sr2 + 11 ≤ 3/20` (`23,839` boxes); `exact31 = exact31_noS + 2 sab ≤ 7/8` (`30,883` boxes). | `A5e: λ₃ > 0.088075523`; `A6: λ₃ > 0.084533206` |
| **Thm B0** (Hesse 81-word geometry) | `exact` | Over `ℚ(i√3)` with Clifford transitivity: `9` interior words (`M9_k` eigs `(0, 1/4, 1/2)`, **7-dim** spectrahedron) + `72` exposed boundary words (**unique** Titov rank-`(1,1,1,1)` POVM, weights `(2/3, 2/3, 2/3, 1)`, exact traceless dual `4H` with eigs `(0,1)³, (0,3/2)`). All `81` fail 3-outcome CFS. | Zero-float in `ℚ(i√3)` |
| **Thm B1a** (Single real `deg ≤ 6` barrier) | `exact` | Single `ℚ-SO(3)³` 4-basis (`sr4 ≈ 0.961981`) matched exactly over `ℚ` on **all `19` real `deg ≤ 6` `S₄`-invariants** by `15` `ℚ³` ONB-excluded tuples + exact `ℤ³ˣ³` dual `H` (`Tr H = −64 < 0`) on word `[0,0,0,1]`. | Inside `cert_farkas_barriers_r8.json.gz` (`59,843 B`) |
| **Thm B1b** (Real `deg ≤ 8 + np` barrier) | `exact` | Convex mixture of **`5` `ℚ-SO(3)³` 4-bases** matched identically over `ℚ` on **all `33/33` (`31` nonzero) real `deg ≤ 8` + non-polynomial (`sr1, sr3, \|t3\|, sab`) invariants** by `23` `ℚ³` ONB-excluded tuples (`+14` beyond R4 `Thm C1`'s `17`!) + **5 exact `ℤ³ˣ³` dual witnesses `H`**. | Inside `cert_farkas_barriers_r8.json.gz` |
| **Thm B2** (Complex Hesse-pert barrier) | `exact` | Single non-viable Eisenstein-perturbed Hesse 4-basis (`phase = (11+5i√3)/14`, `t3_im² = 470/9261`) matched over `ℚ` on **all `20/20` complex `deg ≤ 6` Bargmann invariants (incl. `t3_im²`!)** by `17` exact `ℚ(i√3)` tuples + exact `ℤ[i√3]³ˣ³` dual `H` (`Tr H = −64 < 0`, word `[0,1,1,2]` + `Z^a` 3-word orbit). | Inside `cert_farkas_barriers_r8.json.gz` |
| **All-stratum BFGS & Cabello contrast** | `numerical` | `16` targets × `11` `ℂ³` strata (incl. signed obtuse `Wk_unr_signed` & `u₃ = 0`): `0` violations (`max ≤ −5.329e−15`). Fixed-`u` `Thm U2` `b₃` convexity fails `> 75%` when `−sr2 < 0` vs `0/2000` for `c_sp ≥ c_sab ≥ 0, c_sr ≥ 0`. `120/120` rank-`(2,2,2,2)` probes admit rank-`≤ 1` vertex (conjecture only). `Cabello_real` IS separated at `deg ≤ 6` (`margin = +2.694e−3`, `r3_adv = +1.958e−9`, kills `499/500 = 99.8%` random `SO(3)³` bases). | [part_a_audit_r8.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sos/results/part_a_audit_r8.json), [part_b_search_r8.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sos/results/part_b_search_r8.json) |
| **Open conjectures (honest boundary)** | `numerical` | Sharp `pure28 ≤ 0` and `exact31 ≤ 0` on `s ∈ (2, 3]`, sharp `6 sp2 + sr2 + 2 t3_re ≤ 8` (vs proved `8201/1000`), and universal complex rank-`≤ (1,1,1,1)` sufficiency remain unproved (`numerical` only). | Clearly separated below |

**One-command sandboxed replay** (stock macOS `/usr/bin/python3 -B`, Python 3.9.6 stdlib only, zero shared imports):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sos
bash verify_all.sh
```

---

## 2. Notation, Strata, and Soundness Architecture (`exact`, Sec 1)

For four unit vectors `ψ₀, ψ₁, ψ₂, ψ₃ ∈ ℂ^d` with Gram matrix `G_{ij} = ⟨ψ_i | ψ_j⟩` and overlaps `r_{ij} = |G_{ij}| ∈ [0, 1]`, write matching pairs `(x₁, y₁) = (r₀₁², r₂₃²)`, `(x₂, y₂) = (r₀₂², r₁₃²)`, `(x₃, y₃) = (r₀₃², r₁₂²)`, matching products `a_m = √(x_m y_m)` ordered `a₁ ≥ a₂ ≥ a₃ ≥ 0`, and matching sums `u_m = x_m + y_m ≥ 2 a_m`. Define the `S₄`-invariant quantities:
- `sr2 = ∑_{i<j} r_{ij}² = u₁ + u₂ + u₃`, `sr4 = ∑_{i<j} r_{ij}⁴`,
- `sp2 = a₁² + a₂² + a₃²`, `sab = a₁ a₂ + a₂ a₃ + a₃ a₁`, `f_{C2} = sp2 + sab`,
- `sadj = ∑_{12 wedges} r_{ij}² r_{ik}² = (sr2² − sr4 − 2 sp2)/2 = u₁ u₂ + u₂ u₃ + u₃ u₁`,
- `t3_re = ∑_{i<j<k} Re(G_{ij} G_{jk} G_{ki})`, `q4_re = ∑_{3 cycles} Re(G_{ab} G_{bc} G_{cd} G_{da})`.

We verify **every** structural reduction over exact `ℚ` / `ℚ[vars]`:
1. **Outcome merging (`|B| → 4`):** Given any finite complex antidistinguishing POVM `{F_b}_{b∈B}`, assign `k(b) := min{k ∈ {0,1,2,3} : ⟨ψ_k|F_b|ψ_k⟩ = 0}` and `M_k := ∑_{k(b)=k} F_b ∈ PSD(ψ_k^⊥)`, `∑_{k=0}^3 M_k = I_d`. Verified on a 6-outcome rational witness with exact exclusion sets `[[0], [0], [1, 3], [1], [2], [3]]` and tie-break partition `[0, 0, 1, 1, 2, 3]`.
2. **Spectral range `sr2 ∈ [2/3, 3]`:** Set `R = ∑_{k=0}^3 |ψ_k⟩⟨ψ_k|`. Since `0 ≤ M_k ≤ P_{ψ_k^⊥} = I_d − |ψ_k⟩⟨ψ_k|`, for every unit `|v⟩`, `4 − ⟨v|R|v⟩ = ∑ ⟨v|P_{ψ_k^⊥}|v⟩ ≥ ∑ ⟨v|M_k|v⟩ = 1 ⇒ λ₁(R) ≤ 3`. Because `Tr(R) = 4`, `Tr(R²) = 4 + 2 sr2 ≤ λ₁² + (4 − λ₁)² = 10 − 2(3 − λ₁)(λ₁ − 1) ≤ 10 ⇒ sr2 ≤ 3` (all `ℂ^d`). For `rank(Ψ) ≤ 3`, the Welch SOS `3(e₁²+e₂²+e₃²) − (e₁+e₂+e₃)² = (e₁−e₂)²+(e₂−e₃)²+(e₃−e₁)² ≥ 0` yields `Tr(G²) ≥ 16/3 ⇒ sr2 ≥ 2/3`.
3. **Exact 8-square all-`ℂ^d` `Thm U1a` (`a₁ + a₂ ≤ 1`):** Setting `s_{ik} := ‖M_k^{1/2} ψ_i‖₂ ≥ 0` (`s_{ii} = 0`, `N_i = ∑_{k≠i} s_{ik}² = 1`), Cauchy–Schwarz gives `r_{ij} ≤ ∑_{k≠i,j} s_{ik} s_{jk}`. In `verify_c2_sos_r8.py` Sec 1c we certify the exact 12-variable `ℚ[s]` identity `N₀ N₃ + N₁ N₂ − 2(A₀₁ A₂₃ + A₀₂ A₁₃) = ∑_{j=1}^8 P_j(s)² ≥ 0` (`8` explicit integer-coefficient squares!).
4. **Why we NEVER apply `Thm U2` to `simple`, `pure28`, `exact31`, `alt34`, or `lam53`:** Round 5 `Thm U2` fixes `u_i > 0` (`∑ u_i ψ_i = 0`) and diagonals of the 4 zero-row-sum PSD matrices `W_k`, varying the imaginary off-diagonal `b_k ∈ [−√H_k/2, +√H_k/2]`. As archived in `results/part_a_audit_r8.json` (`thm_u2_fixed_u_b3_endpoint_test_2000`, `seed = 20260842`, `numerical`), inequalities with negative `−sr2` **fail** separate `b₃` endpoint dominance in `> 75%` of random trials (`simple: 1572/2000`, `max_gap = 0.6695`; `pure28: 1536/2000`, `5.5335`; `exact31: 1519/2000`, `6.0923`; `alt34: 1546/2000`, `6.8724`; `lam53: 1545/2000`, `19.9477`), whereas every inequality with `c_sp ≥ c_sab ≥ 0, c_sr ≥ 0` has **`0/2000`** failures (`max_gap = 0.0000`).
5. **Exact convexity & all-stratum closure ONLY for `c_sp ≥ c_sab ≥ 0, c_sr ≥ 0`:** Fixing unit complex phases `e^{i φ_r}` so `sab = ∑_r Re(e^{i φ_r} C_r)`, we prove over `ℚ[vars]`:
   - *Interior `rank(Ψ) = 3, u_i > 0` (`Thm U2`):* `(1/2)(u₀ u₁ u₂)² ∂²/∂b₃² ≥ (c_sp − c_sab)(x²+y²+z²) + (c_sab/2)[(x−y)²+(y−z)²+(z−x)²] + c_sr(u₀²+u₁²+u₂²) ≥ 0`, forcing all 4 `W_k` to rank `≤ 1` (`4 b_k² = H_k`).
   - *Coplanar boundary `u₃ = 0, u₀,u₁,u₂ > 0`:* The same formula handles `b₃`, and on each complex disk `|z_k|² ≤ α_k d_k` (`k = 0,1,2`), the real Laplacian `(1/4)Δ_{z_k} ≥ (c_sp − c_sab/2)(p²+q²) + (c_sab/2)(p−q)² + c_sr(u_i⁻²+u_j⁻²) ≥ 0` (subharmonic!), forcing `|z_k|² = α_k d_k` (rank `≤ 1` for all 4 `M_k`).
   - *Double zero `u₂ = u₃ = 0` (`ψ₀ = ±ψ₁`):* `{ψ₀, ψ₂, ψ₃}` is 3-outcome CFS (`x²+y²+z²+2xyz ≤ 1 ⇒ 2xy ≤ 1−z`). Verified directly via exact convex endpoint algebra on `p ∈ [0, (1−z)/2]` and `z ∈ [0, 1]` for all 6 `d4` targets and `f_{C2}`.
   - *`rank(Ψ) ≤ 2`:* Restrict `M_k` to `ℂ²` (automatically rank `≤ 1`), form the `2×4` Naimark isometry `V`, pick any unit `v ∈ ker(V)` (`dim = 2`), and lift `a_k = V^* ψ_k ∈ H_k(v) ⊂ v^⊥ ≅ ℂ³` with **identical** Gram matrix `G` (verified on an exact rational Pythagorean square).
   - *`M₃ = 0` (3-outcome Bob) self-contained closure into `v > 0` `H_i(v)`:* By the exact CFS SOS (`(s₀₁s₁₂s₂₀ − s₀₂s₁₀s₂₁)²`) and quadratic discriminant factorization `Δ = (1−r₀₁²−r₀₂²−r₁₂²−2r₀₁r₀₂r₁₂)(1−r₀₁²−r₀₂²−r₁₂²+2r₀₁r₀₂r₁₂) ≥ 0`, any 3-state CFS triple in `ℂ³` admits an orthonormal excluding basis `{e₀, e₁, e₂}` (`ψ_k[k] = 0`). Pick unit `u ∈ ψ₃^⊥`, set `v(ε) = (ε u₀, ε u₁, ε u₂, √(1−ε²))`, `a₃(ε) = (ψ₃, 0)`, `a_k(ε) = (ψ_k, −ε(u^* ψ_k)/√(1−ε²))/norm`, and apply diagonal unitary rephasing `D_u` to get `ṽ(ε) ≥ 0` with **`≥ 2` strictly positive entries**. Since `rank([v, e_i]) = 2` for every `i` whenever `v` has `≥ 2` nonzero entries (verified over `ℚ` across all `6` two-zero and `4` one-zero patterns), `H_i(v(δ)) → H_i(v)` smoothly as `v(δ) = (v + δ·1)/‖v + δ·1‖ → v`, closing **every** stratum into `v > 0` `H_i(v)`!

---

## 3. Part A: Exact Antidistinguishability Certificates & Theorems (`exact`, Secs 2–4)

### 3.1 Exact Sharp (`ε = 0`) All-`ℂ^d` Cauchy–Schwarz SOS Certificates (Sec 2)

For any 4-tuple in **any** finite dimension `ℂ^d`, `|φ⟩ = s₀ ⊗ s₁ ⊗ s₂ ⊗ s₃ ∈ ℝ⁸¹` is real and unit-norm, so `ρ = |φ⟩⟨φ|` is invariant under all `16` partial transposes `T_m` (`m ∈ 0..15`). Symmetrizing pure-integer strictly-PD parity blocks `K_p W_p K_p^T` over the `384`-element group `S₄ × PT₁₆` yields an **exact 6,561-entry integer matrix identity** (`use_dnn = False`, zero nonnegative matrix `N`, zero rational corrections):

| Cert | File | Gzip B | Inequality (all `ℂ^d`, `ε = 0`) | `scale_D` | Active Blocks (total rank) | `max \|W\|` | Min `LDLᵀ` pivot |
| :--- | :--- | ---: | :--- | ---: | :---: | ---: | ---: |
| **Thm A1** | `certs/cert_allcd_2sp2_sr2.json.gz` | `422` | `2 sp2 + sr2 ≤ 4` | `12,000` | `2` (`1100`: r7, `1111`: r6; **13**) | `216,048` | `18,312.57` |
| **Thm A2** | `certs/cert_allcd_fc2_32_27.json.gz` | `564` | `f_{C2} = sp2 + sab ≤ 32/27` | `36,000` | `3` (`0000`: r11, `1100`: r9, `1111`: r8; **28**) | `259,456` | `3,635.99` |

- **Cor A1a (`exact`, all `ℂ^d`):** `6 sp2 + 4 sr2 ≤ 15` (`= 3(2 sp2 + sr2 − 4) + (sr2 − 3)`).
- **Cor A1b (`exact`, all `ℂ^d`):** `sp2 + sr2 ≤ 7/2` (`= (1/2)(2 sp2 + sr2 − 4) + (1/2)(sr2 − 3)`).
- **Thm A2 sharpness (`exact`):** `ℂ⁴` regular tuple `((1,1,1,1) − e_k)/√3` gives `r_{ij} = 2/3 ⇒ sp2 = sab = 16/27 ⇒ f_{C2} = 32/27` (closing Round 5 `Thm U1b`'s gap `693166759/584672400 ≈ 1.185564 → 32/27 ≈ 1.185185` with zero gap!).

### 3.2 Six Exact Full Complex Phase-Free Degree-4 `ℂ³` Matrix-SOS Certificates (Sec 3)

Working in the projective frame `F_i(x)` (`x_k = 1/v_k > 0`, `w_k = x_k² > 0`, `S₄`-equivariant `16×16` operators over `ℤ`), each `pc1816_c3_d4_pf_s4_v1` certificate proves `rhs·G_ten(w) − (c_sp O_d + c_sr Sr2) − c_sab ∑_{r=0}^2 Re(e^{i φ_r} C_r) = (1/(24 D)) ∑_{π∈S₄} ∑_c U_π^T H_c(P_π w, θ)^{T_{m_c}} U_π` across **all `35` degree-4 monomials** (`31` nonzero + `4` zero; `35 × 4 × 256 = 35,840` exact `ℤ` equations per cert, `scale_D = 10⁸`, `50` canonical blocks, `total_dim = 608`, `max_gershgorin_shift = 2`):

| Cert | File | Gzip B | Inequality (`ℂ³`) | `n_corr` | LCM bits | Min `LDLᵀ` pivot | `ℂ³` BFGS max (`numerical`) |
| :--- | :--- | ---: | :--- | ---: | ---: | ---: | ---: |
| `d4_111` | `certs/cert_d4_111.json.gz` | `21,650` | `sp2 + sab + sr2 ≤ 3751/1000` | `112` | `69` | `1,554.42` | `3.750000` (`15/4`) |
| `d4_211` | `certs/cert_d4_211.json.gz` | `21,810` | `2 sp2 + sab + sr2 ≤ 4291/1000` | `111` | `66` | `9,929.87` | `4.250000` (`17/4`) |
| `d4_522` | `certs/cert_d4_522.json.gz` | `22,274` | `5 sp2 + 2 sab + 2 sr2 ≤ 9201/1000` | `109` | `67` | `9,425.57` | `9.000000` (`9`) |
| `d4_432` | `certs/cert_d4_432.json.gz` | `24,216` | `4 sp2 + 3 sab + 2 sr2 ≤ 9001/1000` | `121` | `70` | `14,965.04` | `9.000000` (`9`) |
| `d4_321` | `certs/cert_d4_321.json.gz` | `23,090` | `3 sp2 + 2 sab + sr2 ≤ 5251/1000` | `115` | `69` | `14,892.02` | `5.250000` (`21/4`) |
| `d4_221` | `certs/cert_d4_221.json.gz` | `23,677` | `2 sp2 + 2 sab + sr2 ≤ 4751/1000` | `120` | `70` | `14,869.23` | `4.750000` (`19/4`) |
| *Pinned R6* | `../../round6/rigidity_c2/certs/cert_c2_exact_t1.json.gz` | `63,394` | `sp2 + sab ≤ 1` (`40` blocks, rk `547`, `57,344` eqs) | — | `586` | `208,863.45` | `1.000000` (`1`) |

- **Cor A4 (`exact`, `ℂ³`):** Substituting the exact 12-variable Hermitian determinant identity `det(G) = 1 − sr2 + 2 t3_re − 2 q4_re + sp2 = 0` (`rank(Ψ) ≤ 3`) and `q4_re ≤ sab` into `d4_522` gives **`6 sp2 + sr2 + 2 t3_re ≤ 5 sp2 + 2 sr2 + 2 sab − 1 ≤ 8201/1000`**.

### 3.3 Exact `ℂ³` Proofs of `simple`, `alt34`, `lam53`, `pure28`, `exact31_noS`, `exact31` (Sec 4)

None of the proofs below calls `Thm U2` on a negative-`sr2` objective:
- **Thm A3 (`simple = 3 sp2 + sadj − 2 sr2 + 1 ≤ 0`, sharp `ε = 0`):** `2 simple = s² − 4s + 2 + 2 sp2 − ∑_{m=1}^3 (x_m − y_m)² ≤ s² − 4s + 2 + 2 sp2`. On `s ∈ [2/3, 2]`, `s² − 4 sp2 = ∑(x_m−y_m)² + 2 sadj ≥ 0 ⇒ 2 simple ≤ (1/2)(3s−2)(s−2) ≤ 0`. On `s ∈ [2, 3]`, **Thm A1** `2 sp2 ≤ 4 − s ⇒ 2 simple ≤ (s−2)(s−3) ≤ 0`. `∎`
- **Exact sharp `pure28 ≤ 0` and `exact31 ≤ 0` on ALL `s ∈ [2/3, 2]`:** Set `t := (sadj/12)^{1/4} ≥ 0`. Pure polynomial SOS identities prove `4 sp2 ≤ s² − 2 sadj = s² − 24 t⁴`, `sadj − 4 sab = ∑_{6 sq} ≥ 0 ⇒ sab ≤ 3 t⁴`, and (via 3-variable AM-GM + double Cauchy–Schwarz across the 4 triples partitioning all 12 wedges) `∑ |t₃| ≤ 4 t³`, whence `det(G) = 0 ⇒ sp2 ≤ s − 1 + 8 t³ + 6 t⁴`. This yields two exact envelopes (`Eq1` decreasing in `t`, `Eq2` increasing in `t`):
  - `pure28`: `Eq1 = (7s−5)(s−2) − 36 t⁴` (instant `≤ 0` on `[5/7, 2]`), `Eq2 = 9s − 18 + 224 t³ + 300 t⁴`.
  - `exact31`: `Eq1 = (s−2)(31s−22)/4 − 36 t⁴` (instant `≤ 0` on `[22/31, 2]`), `Eq2 = 10s − 20 + 248 t³ + 336 t⁴`.
  - On `[2/3, 5/7]` (resp. `[2/3, 22/31]`), splitting at `t₀(s) = 1/3 − (s − 2/3)/4` yields non-positive exact Bernstein coefficients for **both** `Eq1(s, t₀(s))` and `Eq2(s, t₀(s))` (vanishing at the tetrahedron `s = 2/3, t = 1/3`). Since `alt34 = pure28 + 2 simple`, `lam53 = 3 pure28 + 5 simple`, and `exact31_noS = pure28 + simple`, all five are `≤ 0` on `[2/3, 2]`.
- **Exact 3-case water-filling SOS on `s ∈ [2, 3]`:** With `u_m = x_m + y_m ≥ 2 a_m` (`a₁ ≥ a₂ ≥ a₃ ≥ 0`), `sadj = u₁u₂ + u₂u₃ + u₃u₁` satisfies three exact `ℚ[u, a]` SOS bounds (decreasing in `(a₁, a₂)`, piecewise quadratic convex in `s`):
  1. `s² − 3 sadj = (1/2) ∑ (u_i − u_j)² ≥ 0` (`sadj ≤ s²/3`),
  2. `(s − 2a₁)(s + 6a₁) − 4 sadj = (u₂−u₃)² + 3(u₁−2a₁)² + 2(u₁−2a₁)(6a₁−s) ≥ 0` (`s ≤ 6a₁`),
  3. `2[4a₁a₂ + 2(a₁+a₂)(s−2a₁−2a₂) − sadj] = 2(d₁²+d₂²+d₁d₂) + 2d₁(4a₁+2a₂−s) + 2d₂(2a₁+4a₂−s) ≥ 0` (`s ≤ 2a₁+4a₂`, `d_m = u_m − 2a_m ≥ 0`).
- **Analytic twin-corner SOS for `q·pure28 + p·simple ≤ 0` (`ε = 0` sharp!):** Writing `ε = 1 − a₁ ∈ [0, ε₀]` and `δ = s − 2 ∈ [0, 4ε − 2ε²]`, `Thm U1a` gives `sp2 ≤ 1 − 2ε + 3ε²` and `Thm A1` gives `sp2 ≤ 1 − δ/2`. Combining `(c_sp − 6q)` of the first with `6q` of the second and Case 2 water-filling gives the exact identity `ub = (c_sadj/4) δ(δ − 4ε) − ε[2p − 3(11q + 2p)ε] ≤ 0` on `ε ∈ [0, 2p/(3(11q+2p))]` (`4/45` for `alt34`, `10/129` for `lam53`).
- **Exact `Fraction` 3D B&B (`s ∈ [2, 3]`, independently verified by both DFS+hull and BFS+all-intersections):**

| Theorem | Polynomial | Proved RHS | `a₁` B&B cap | DFS Boxes (`verify_c2_sos_r8.py`) | Leaves |
| :--- | :--- | :---: | :---: | ---: | ---: |
| **Thm A5s** (`sharp ε=0`) | `34 sp2 + 13 sadj − 23 sr2 + 12` | **`0`** | `41/45` | `6,631` | `3,316` |
| **Thm A5s2** (`sharp ε=0`) | `99 sp2 + 38 sadj − 67 sr2 + 35` | **`0`** | `119/129` | `29,179` | `14,590` |
| **Thm A5** | `28 sp2 + 11 sadj − 19 sr2 + 10` | **`2/5`** | `1` | `33,279` | `16,640` |
| **Thm A5e** | `31 sp2 + 12 sadj − 21 sr2 + 11` | **`3/20`** | `1` | `23,839` | `11,920` |
| **Thm A6** | `31 sp2 + 2 sab + 12 sadj − 21 sr2 + 11` | **`7/8`** | `1` | `30,883` | `15,442` |

---

## 4. Universal Two-Qutrit `4×B` State Bounds (`exact`, Sec 5)

For any pure bipartite state `|Ψ⟩ ∈ ℂ³_A × ℂ^{d_B}_B` with Alice marginal `G` (including rank-deficient `G`) and 4 arbitrary finite complex Alice POVMs refined to rank-one `{|u_{x,j}⟩⟨u_{x,j}|}` (`∑_j |u_{x,j}⟩⟨u_{x,j}| = I₃`, `p_{x,j} = ⟨u_{x,j}|G|u_{x,j}⟩`, `|ψ_{x,j}⟩ = G^{1/2}|u_{x,j}⟩/√p_{x,j}`):
- `E[sr2] = 6 Tr(G²)`, `E[sp2] = 3 (Tr G²)²` (exact by independence),
- `E[sadj] = 12 ∑_j p_j ⟨ψ_j|G|ψ_j⟩² ≥ 12 (Tr G²)²` (Titu/Cauchy–Schwarz; zero-probability terms have `p_j = 0` and `⟨u_j|G²|u_j⟩ = 0`),
- `E[sab] ≥ E[q4_re] = 3 Tr(G⁴)`, and `E[t3_re] = 4 Tr(G³)`.

Since `Tr(G²)` is convex on density matrices, every bound of the form `Tr(G²) ≤ x*` holds simultaneously for **every pure component `|Ψ_j⟩ ∈ supp(ρ)`**, for **`ρ_A`** directly on `ℂ³ × ℂ^{d_B}` (all finite `d_B ≥ 1`), and for **`ρ_B`** on `ℂ³ × ℂ³`. Exact 1-line `ℚ[vars]` SOS identities give `max λ₁ = (1 + √(6x−2))/3`, `min λ₃ = (1 − √(6x−2))/3`, and `min (s₃/s₁)²` via `2(1+r+r²)(a²+b²+c²) − (1+r²)(a+b+c)² = [2(1+r+r²)a − (1+r)(a+b+c)]² ≥ 0` (`c = ra`). All rational brackets below have width `≤ 10⁻⁸` (`10⁻⁹` root grid) in `results/c2_sos_exact_summary_r8.json`:

| Bound Source | Scope | Born Quadratic / Form | `Tr(G²) <` | `λ₁(G) <` | `λ₃(G) >` | `s₃/s₁ >` |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: |
| *R5 Thm U1b* (`α=11/16`, prior) | all `ℂ^d` | — | — | `0.634640` | `0.001247` (`α=17/25`) | — |
| *R6 Thm C2* (prior) | `ℂ³` | `3(Tr G²)²+3 Tr G⁴ ≤ 1` | `0.471696239` | `0.604458745` | `0.029619756` | `0.246040201` |
| *R7 `C2 ∩ T5(4)`* (prior) | `ℂ³` | — | `0.471692044` | `0.604458745` | `0.029631661` | `0.246040201` |
| **R8 Thm A2** (`f_{C2} ≤ 32/27`) | **all `ℂ^d`** | `3(Tr G²)²+3 Tr G⁴ ≤ 32/27` | — | `0.640070946` (`320035473/500000000`) | *(rank-2 `−13/216`)* | — |
| **R8 Thm A3** (`simple ≤ 0`) | `ℂ³` | `21x² − 12x + 1 ≤ 0` | `0.470142065` (`94028413/200000000`) | `0.635336349` | `0.031330318` | `0.252520413` |
| **R8 Thm A1** (`2sp2+sr2 ≤ 4`) | **all `ℂ^d`** | `6x² + 6x − 4 ≤ 0` | `0.457427109` (`457427109/10⁹`) | `0.620960147` | `0.045706519` | `0.306416034` |
| **R8 Cor A4** (`8201/1000`) | `ℂ³` | `18x² + 6x + 8 Tr G³ ≤ 8.201` | — | `0.608574967` | `0.047680377` | — |
| **R8 Thm A6** (`exact31 ≤ 7/8`) | `ℂ³` | `237x²+6 Tr G⁴−126x+81/8 ≤ 0` | — | `0.579076894` | `0.084533206` | — |
| **R8 Thm A5s** (`alt34 ≤ 0`, sharp) | `ℂ³` | `43x² − 23x + 2 ≤ 0` | `0.425598495` (`85119699/200000000`) | `0.581345648` | `0.085321019` | `0.424867660` |
| **R8 Thm A5s2** (`lam53 ≤ 0`, sharp) | `ℂ³` | `753x² − 402x + 35 ≤ 0` | `0.424323801` (`424323801/10⁹`) | `0.579626476` | `0.087040191` | `0.429430355` |
| **R8 Thm A5e** (`3/20`) | `ℂ³` | `237x² − 126x + 217/20 ≤ 0` | `0.423560423` (`423560423/10⁹`) | `0.578591143` | `0.088075523` | `0.432162037` |
| **R8 Thm A5 (`pure28 ≤ 2/5`)** | **`ℂ³`** | **`180x² − 95x + 8 ≤ 0`** | **`0.422611608`** (`52826451/125000000`) | **`0.577298187`** (`577298187/10⁹`) | **`0.089368479`** (`89368479/10⁹`) | **`0.435556948`** (`108889237/250000000`) |

- Exact Schmidt amplitude brackets under **Thm A5**: **`s₁ < 759801413/10⁹ = 0.759801413`**, **`s₃ > 74736403/250000000 = 0.298945612`**.
- **Strict subsumption (`exact`):** Since `Tr(G²) < 423/1000` implies `λ₁ < 58/100`, `λ₃ > 89/1000`, and `s₃/s₁ > 43/100`, **Thm A5** strictly implies:
  1. Condition `(i)`: `(s₂ + s₃)² ≥ (1 − λ₁) + 2 λ₃ > 598/1000 > 580/1000 > s₁²`;
  2. Round 6 **Thm C2**: `3(Tr G²)² + 3 Tr(G⁴) ≤ 3 x (x + λ₁²) < 4818393/5000000 = 0.9636786 < 1`;
  3. Round 7 **`T5(4)`**: `4(s₁−s₂+s₃)(s₁+s₂+s₃) − s₁(2s₁+s₃) ≥ s₁²(8t² + 3t − 2) > (1923/2500) s₁² > 0` (`t = s₃/s₁ > 43/100`; sharp **Thm A5s** also strictly subsumes `T5(4)` via `t > 42/100`).
- **Separating witnesses (`exact`):** Both `W_sep1` (`s ∝ (17, 10, 10)`, `‖s‖² = 489`, `Tr G² ≈ 0.432923`, `F_{C2} ≈ 0.938757 < 1`, `T5(4)` integer margin `+1,768 > 0`) and `W_sep2` (`s ∝ (13, 13, 4)`, `‖s‖² = 354`, `Tr G² ≈ 0.457867`, `F_{C2} ≈ 0.940601 < 1`, `T5(4)` margin `+90 > 0`) pass BOTH Round 6 `Thm C2` and Round 7 `T5(4)` strictly yet are **excluded by Thm A5 and Thm A5s**.
- **Rank-`≤ 2` margin & Round 5 `Thm S2` intersection (`exact`):** At `x = 1/2`, `180 x² − 95 x + 8 = +11/2 > 0`. On `λ₃(G)`, **Thm A5** multiplies Round 7's `29631661/10⁹` by **`3.015979×`** (`> 3.015×`), narrowing Round 5 `Thm S2`'s single-shared-ray window (`λ₃ < 65301/250000 = 0.261204`) to **`(89368479/10⁹, 65301/250000) = (0.089368479, 0.261204)`** — trimming **`> 34.21%`** of `(0, 0.261204)` (`~34.2141%`).

---

## 5. Part B: Exact Hesse 81-Word Geometry & Rational Farkas No-Go Barriers (Sec 6)

### 5.1 Theorem B0: Exact `ℚ(i√3)` Geometry of All 81 Hesse 4-MUB Words (`exact`)

With `B₀ = I₃`, `B₁ = F`, `B₂ = diag(1, ω, ω) F`, `B₃ = diag(1, ω², ω²) F` (`ω = (−1+i√3)/2`), the 4 unitary Clifford generators `X, Z, diag(1, ω, ω), F` partition the `81` words transitively into **exactly two orbits**:
- **9 interior words** (orbit of `(0,0,0,0)`, `(t3_re, t3_im², q4_re, q4_im²) = (0, 4/27, −1/3, 0)`): exact antidistinguishing POVM `M9_0 = (1/8)[[0,0,0],[0,3,1],[0,1,3]]`, `M9_1 = (1/24)[[8,−4,−4],[−4,5,−1],[−4,−1,5]]`, `M9_2 = D_ω M9_1 D_ω^*`, `M9_3 = D_{ω²} M9_1 D_{ω²}^*` (`∑ M9_k = I₃`, `M9_k ψ_k = 0`, exact eigenvalues `(0, 1/4, 1/2)` each). The affine constraint map `ℝ¹⁶ → ℝ⁹` has exact rank `9`, so the antidistinguishing spectrahedron is **7-dimensional**.
- **72 exposed boundary words** (orbit of `(0,0,0,1)`, `(1/2, 7/108, 1/6, 1/36)`): **unique** rank-`(1,1,1,1)` Titov POVM `M_k = (1/3)|m_k⟩⟨m_k|` with `m₀ = (0, −ω, 1)`, `m₁ = (1, 0, −1)`, `m₂ = (−ω², 1, 0)`, `m₃ = (1, ω, 1)` (weights `(2/3, 2/3, 2/3, 1)`). Uniqueness is certified over exact `ℚ(i√3)` by the traceless Hermitian dual witness
  $$4H = \begin{pmatrix} -4 & -4 + 2i\sqrt{3} & -1 + 3i\sqrt{3} \\ -4 - 2i\sqrt{3} & 2 & -1 + i\sqrt{3} \\ -1 - 3i\sqrt{3} & -1 - i\sqrt{3} & 2 \end{pmatrix}$$
  whose restrictions to `ψ_k^⊥` have exact eigenvalues `(0, 4), (0, 4), (0, 4), (0, 6)` (i.e. `(0, 1)³, (0, 3/2)` for `H`), rank-1 kernels `span(m_k)`, and `4` linearly independent projectors `|m_k⟩⟨m_k|` (exact `ℚ` rank `4` in `ℋ₃`).
- **3-outcome exclusion:** Every triple from all `81` words has `r_{ij}² = 1/3`, giving `∑ r_{ij}² + 2 ∏ r_{ij} = 1 + 2/(3√3) > 1`, violating 3-state CFS.

### 5.2 Theorems B1a, B1b, B2: Exact Rational Farkas No-Go Barriers (`exact`)

All three certificates live in `certs/cert_farkas_barriers_r8.json.gz` (`59,843 B` gzip) and include **exact integer separating dual witnesses `H`** (`Tr(H) < 0`, `H|_{ψ_k^⊥} ≻ 0` strictly PD on every `k ∈ {0,1,2,3}`) certifying non-viability (`W = ∅` at `G = I₃/3`) with zero floating point:

- **Thm B1a (`exact`, single real `deg ≤ 6` barrier):** The single rational `SO(3)³` 4-basis defined by quaternions `[(1,1,−2,3), (−1,0,1,−1), (3,−1,2,2)]` (`sr4 ≈ 0.961981`) has its 81-word uniform Born mean matched **identically over `ℚ`** on all **`19` real `deg ≤ 6` polynomial `S₄`-invariants** by a strictly positive convex combination of **`15` `ℚ³` ONB-excluded 4-tuples** (`max_den_bits = 1,143`). Non-viability is certified by an exact `ℤ³ˣ³` symmetric `H` (`Tr H = −64`) on word `[0, 0, 0, 1]`. Hence *no* linear Born-weighted `deg ≤ 6` polynomial inequality can rule out all real 4-bases!
- **Thm B1b (`exact`, real `deg ≤ 8 + non-poly` mixture barrier):** A strictly positive rational convex combination of **`5` `ℚ-SO(3)³` 4-bases** matches a strictly positive rational convex combination of **`23` `ℚ³` ONB-excluded 4-tuples** **identically over `ℚ`** on all **`33/33` (`31` nonzero) real `deg ≤ 8` + non-polynomial (`sr1, sr3, |t3|, sab`) `S₄`-invariants** (`max_den_bits = 4,988`, **`+14` invariants beyond Round 4 `Thm C1`'s `17`!**). Every one of the `5` bases carries its own exact `ℤ³ˣ³` dual witness `H` (`words = [0,2,1,0], [0,0,2,1], [0,1,2,0], [1,0,0,0], [1,0,0,0]`). Hence *no* linear Born-weighted inequality in these 31 real invariants can exclude `SO(3)³` globally!
- **Thm B2 (`exact`, single complex Hesse-perturbation `deg ≤ 6` barrier):** The single Eisenstein-perturbed complex Hadamard 4-basis `B₃ = diag(1, ω² p, ω² p^*) F` with `p = (11 + 5i√3)/14` (`11² + 3·5² = 14²`, `E[t3_im²] = 470/9261`) has its 81-word uniform Born mean matched **identically over `ℚ`** on all **`20/20` complex `deg ≤ 6` Bargmann `S₄`-invariants (including `t3_im²`!)** by a strictly positive convex combination of **`17` exact `ℚ(i√3)` antidistinguishable 4-tuples** (`9 onb_eis`, `4 r1111_om`, `2 r1111_eis`, `1 r1111_v3z`, `1 hesse`; `max_den_bits = 2,962`, `0` interior numerical POVMs). Non-viability is certified by an exact `ℤ[i√3]³ˣ³` Hermitian dual `H` (`Tr H = −64`) on word `[0, 1, 1, 2]` (and its `3`-word `Z^a` cyclic orbit; note the JSON metadata field `n_non_antidist_words = 3` reflects bounded-norm dual `‖H‖_F ≤ 5` counting, while unconstrained primal SDP found additional failing words — only the exact certified `3`-word orbit is claimed `exact`). Hence *no* `deg ≤ 6` complex Bargmann Born-weighted inequality can isolate Hesse!
- **Sharp contrast (`numerical`, `results/part_b_search_r8.json`):** Although `SO(3)³` cannot be globally excluded at `deg ≤ 6` (Thm B1a), `Cabello_real` (`M = (1/3)[[−1,2,2],[2,−1,2],[2,2,−1]]`, `D₁ = diag(1,−1,1)`, `D₂ = diag(1,1,−1)`, `9/81` failing words, `max_tau = 0.276596`, `sr4 = 0.997714`) **is** separated from `conv(A_{ℝ³})` in the 19-invariant `deg ≤ 6` real space (`rank = 15`, `final_pool = 12,110`, serialized `hyperplane_w_19`, `cabello_margin = +2.693718e−3`, 40-start `ℝ³` adversarial max `+1.957509e−9`, `ℂ³` adversarial max `+1.181840e−2`, killing **`499/500 = 99.8%`** of random `SO(3)³` 4-bases!).

---

## 6. Verification, Controls, and File Inventory

- **Exact positive controls (`exact`, Sec 7a):** `ℂ³` twin (`simple = pure28 = alt34 = lam53 = 0`, `2sp2+sr2 = 4`), `ℂ³` tetrahedron (`pure28 = exact31 = 0`, `simple = −2/27`, `alt34 = −4/27`), `ℂ³` triple+orth (`sr2 = 3`, `simple = −2`), `ℂ³` interior `f_{C2} = 1` (`sr2 = 11/4, sp2 = sab = 1/2`), `ℂ⁴` regular `((1,1,1,1)−e_k)/√3` (`f_{C2} = 32/27`, `6sp2+sr2+2t3_re = 232/27`, `pure28 = +2`, `2sp2+sr2 = 104/27 ≤ 4`), and `ℂ⁴` ONB (`simple = +1, pure28 = +10, exact31 = +11, alt34 = +12, lam53 = +35`).
- **Supplemental adversarial complex fuzz (`numerical`, non-load-bearing, Sec 7b):** `2,800` random complex 4-tuples (`400` each across `r1111, r2111, r2211, r2221, r2222, r1110, C2`, `seed = 20260877`, `max_orth_err < 1e−12`, `0` violations across all `16` inequalities), plus `50` `M₃ = 0` closure continuity tests (`ε = 10⁻⁴`, `max Gram diff < 1e−6`) and `100` random all-`ℂ^d` Cauchy–Schwarz tests (`0` violations).
- **Hostile negative controls (`exact`, Sec 8 & independent verifier):** **`36/36`** rejected in `verify_c2_sos_r8.py` (duplicate JSON keys, `NaN`/`Infinity`/`−Infinity`, `bool`/`float` as `int`, Bareiss/`LDLᵀ` semidef/indef, schema/extra-key/`use_dnn`/nonzero `n_orb`/key-vs-parity/drop-block/`+1` identity on all-`ℂ^d`, schema/extra-key/key-vs-tag/family/PPT-mask/unreduced/lower-tri/dup/Gershgorin-spike/`+1` identity on `d4`, non-ONB/non-unit/weight/`H`-trace/tuple-kind/complex-`H` on Farkas, non-traceless Hesse `4H`, over-tight `pure28 ≤ 1/5` & `alt34 ≤ −1/20` B&B) **plus `15/15`** rejected in `verify_c2_sos_r8_indep.py` (incl. bottom-right reverse-corner PD break, cert swap bypass, zip-length mismatch, and bool-in-`H`).
- **Files in `round8/c2_sos/`** (all listed in `SHA256SUMS`; zero `__pycache__`/`.pyc`/`.tmp`/Mach-O):
  - `verify_c2_sos_r8.py` — primary standalone stock Python 3.9.6 stdlib verifier (`37.54 s` initial run; `285,506` exact `ℤ` SOS eqs, Bareiss + forward `Fraction` `LDLᵀ`, DFS 3D B&B, Part B, `36` negative controls).
  - `verify_c2_sos_r8_indep.py` — independent zero-shared-import verifier (`~48 s`; reverse-order `Fraction` `LDLᵀ` `n−1 → 0`, forward-scatter `ℤ` replay, FIFO-BFS 3D B&B, independent Part B, `15` tamper controls).
  - `verify_all.sh`, `SHA256SUMS`, `REPORT.md`.
  - `certs/` (`9` files, **`197,546 B = 0.188395 MiB`** total): `cert_allcd_2sp2_sr2.json.gz`, `cert_allcd_fc2_32_27.json.gz`, `cert_d4_{111,211,221,321,432,522}.json.gz`, `cert_farkas_barriers_r8.json.gz`.
  - `results/` (`3` files): `c2_sos_exact_summary_r8.json` (`exact` except Sec 7b fuzz sub-dict), `part_a_audit_r8.json` (`numerical`), `part_b_search_r8.json` (`numerical`).
