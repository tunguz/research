# PC-1816 Round 5 — Track 3 (`rigidity4`): Analytic, Exact Global, and Non-Projective Rigidity for Four-Setting Two-Qutrit Configurations

**Scope & Status:** All artifacts live exclusively under `round5/rigidity4/`. Prior rounds (`round3/`, `round4/`, `followup/`, `nonmax/`), `RESULTS.md`, and `HANDOFF.md` are untouched. The global unrestricted `4×B` uniqueness conjecture (that Hesse at `G = I_3/3` is the unique viable 4-setting configuration over all projective bases and rank-1 POVMs) remains **OPEN** globally, as does the general `5×8` / `6×7` minimum-settings problem (`5×9 = 45` unbeaten).

Every claim below carries an explicit tag: `exact` (zero floating-point proof steps, replayed by stock Python 3.9 stdlib with assertions enabled), `numerical`, `negative search`, or `literature`. Every numerical figure matches an archived JSON receipt in `results/`.

---

## Executive Summary

| Result | Scope (States / Bob POVMs / Alice Settings) | Label | Standalone Exact Verifier / Receipt |
|---|---|---|---|
| **Thm U1a** (`4`-line exact SOS) | `a+b <= 1`, `a+b+c <= 4/3`, `5(a^2+b^2+c^2)+3(ab+bc+ca) <= 5` ⇒ `15(Tr G^2)^2 + 9 Tr(G^4) <= 5`, `λ_1(G) < 0.644225 < 2/3` — **all `ℂ^d`**, all finite complex Alice & Bob POVMs | `exact` | `verify_universal_4state.py` |
| **Thm U1b** (7 exact `18×18`/`9×9` 3-way PPT certs, 105 Bareiss SPD blocks) | `a^2+b^2+c^2 + (17/25)(ab+bc+ca) <= 1` ⇒ `75(Tr G^2)^2 + 51 Tr(G^4) <= 25` ⇒ **`λ_1(G) < 0.635337`** (`s_1 < 0.797081`), **`λ_3(G) > 0.001247`** (`s_3 > 0.035312`, **excludes all `rank(G) <= 2` via `201/200 > 1`!**); `α = 11/16` gives **`λ_1(G) < 0.634640`**; `f_{C2} <= 693166759/584672400 ≈ 1.185564` (sharp `ℂ^4` limit `32/27 ≈ 1.185185`) | `exact` | `verify_universal_4state.py` + `cert_ppt18_cuts.json` |
| **Thm U2** (`4`-Heron-triangle Laplacian reduction) | Reduces `max f_{C2}` over all finite-outcome Bob POVMs on `rank(G)=3, u_i>0` states in `ℂ^3` to rank-1 `(1,1,1,1)` corners `4 b_k^2 = H_k` via separate convexity in each `b_k` | `exact` | `verify_universal_4state.py` |
| **4-outcome `ℂ^3` `f_{C2} <= 1` + `simple` / `pure28` / `exact31`** | 900 Heron rank-1 BFGS restarts (3 sign orbits, max `<= 1 - 3.88e-8`), 800 direct `(1,1,1,1)`/`(2,1,1,1)` BFGS restarts (all max `<= -1.07e-14`..`-1.04e-11`), `60/60` 16×16 4-qubit PPT (`max <= 1 + 1.63e-8`), `15/15` verified 32×32 complex-phase PPT (`max <= 1 - 5.28e-9`) | `numerical` | `results/c2_4outcome_audit.json` |
| **Thms S1, S2, S3** (shared-ray exclusions) | **S1** (10D complex projective + ∞-dim non-projective two-shared-ray star): `W = ∅` (`E[∑ r^2] >= 28/9 > 3`). **S2** (single shared ray): `G|v>=0` or `λ_3(G) < 0.261204` (`I/3` fails `11/9 > 1`); 3 orthogonal shared rays ⇒ `W = ∅` (`11/9 > 1`). **S3** (6D complex + ∞-dim non-projective disjoint orthogonal shared rays): `W = ∅` (`E[(a+b+c)^2] >= 17/9 > 16/9`). All `ℂ^3` states & all finite complex POVMs | `exact` | `verify_universal_4state.py` |
| **Thm A-R5** (Procrustes 24D Hesse local rigidity) | `C_err = 0`, `L_K^T L_K = 27 I_{16}`, 8 Weyl-block avg `Q_{trM2}`: `ρ_A = 23/500 = 0.0460`; **unaligned projector radius `d_0 = 187/10000 = 0.0187` (`18.7×` wider than Round 4's `1/1000`!)**; unaligned basis radius `23/1000 = 0.0230` | `exact` | `verify_hesse_povm_local.py` |
| **Thm B-R5** (6D `{M_0, M_1, M_2, B_3}` local rigidity) | `L_{K3}^T L_{K3} = 18 I_6`, 28 exact `ℚ(√3)` sparse LP duals, rank-2 trace sharpening: **`ρ_{B3} = 8/125 = 0.0640`** (`7.1×` Round 4's `0.009`), projector radius `d_{0,B3} = 261/5000 = 0.0522` | `exact` | `verify_hesse_povm_local.py` |
| **Thm P-R5** (non-projective clustered POVM local rigidity) | **ALL finite outcome counts, ALL effect ranks (1, 2, 3), ZERO minimum weight (`w_min = 0`)**: every spectral component within **`δ_0 = 33/50000 = 0.00066`** of Hesse projectors ⇒ `G = I/3` and every effect is a positive scalar multiple of a single `U|b_{x,j}⟩⟨b_{x,j}|U^*` (no rank `>= 2` effects viable); linear cusp corollary `c_lin = 0.023955` (`0.011977` at `‖H‖_F = 1`) | `exact` | `verify_hesse_povm_local.py` |
| **Thm R4-global** (4 global real 3D/4D families, pure `ℤ`/`ℚ`) | `W = ∅` over all complex states & POVMs for `R3_cab` (3D Helmert/trigonal `O_trig`, `582` D), `R4_d1` (4D extending R4 `R1`, `1,078` D), `R4_cyc` (4D reflection-free cyclic, `2,946` D), `R4_zy_diag` (4D generic zero-shared-ray `R_z(θ)R_y(θ)`, `9,912` D) — total `14,518` exact 3-way S-lemma D-leaves | `exact` | `verify_real4d_global.py` + `cert_real4d_global.json.gz` |
| **Thm C4-global** (2 global complex non-Hadamard families completing *any* qutrit MUB triple) | 5-line MUB-triple uniqueness lemma + **`C3_OM3`** (3D `{A_0,A_1,A_2, O M_3}`, all `O ∈ O(3)`: unique viable point `O M_3 ~ M_3` at `G = I/3`, `874` exact `H`-leaves into Thm B-R5 + `20,346` D-leaves) + **`C4_dsym_SO3`** (4D `{A_0,A_1,A_2, diag(1,e^{ia},e^{-ia}) O}`, all `a ∈ ℝ, O ∈ O(3)`: `W = ∅`, `900` D-leaves) | `exact` | `verify_complex4d_global.py` + `cert_complex4d_global.json.gz` |
| **Logged Stinespring POVM search** | 17 complex/real families (136 total restarts, 124/136 strict-valid; FD grad check `rel_err = 5.50e-5`, Hesse control `2.70e-11`), 8-point fixed-Hesse split-ray cusp curve, tetrahedron covariant & rank-2 controls; strict (`0`-slack) and soft (`±0.01`) reported separately (`max_comp_err <= 2.68e-15`) | `negative search` | `results/povm_search_r5.json` |
| **Logged joint `4×10`/`4×11` search** | 5 non-projective configs (`[3,3,3,4], [3,3,4,4], [4,4,4,4]` vs `B = 10, 11`), `0` viable configurations found (`best_strict τ_F >= 0.032897`) | `negative search` | `results/joint_4x10_11.json` |

---

## 1. Universal All-Dimension, All-POVM Four-State Inequalities & Marginal State Bounds (`exact`)

### 1.1 Convention & Setup
For any bipartite two-qutrit state `ρ` with Alice reduced state `G = Tr_B(ρ)` (`G >= 0, Tr G = 1`; equivalently pure state `|Ψ⟩ = (I ⊗ G^{1/2})|Ω⟩`, absorbing transposition into `E_{x,a}`), let Alice's 4 finite-outcome complex POVMs be `E_x = {E_{x,a}}` (`E_{x,a} >= 0, ∑_a E_{x,a} = I_3`, discarding zero effects). Spectral-decomposing each nonzero `E_{x,a} = ∑_r w_{x,a,r} |u_{x,a,r}⟩⟨u_{x,a,r}|` (`w > 0`) yields a rank-1 refinement that remains viable whenever `E` is viable: any Bob effect `M_x >= 0` satisfying `Tr(M_x G^{1/2} E_{x,a} G^{1/2}) = 0` annihilates every steered vector `G^{1/2}|u_{x,a,r}⟩`.

For any four pure states `|ψ_0⟩, …, |ψ_3⟩` in **any** Hilbert space `ℂ^d` (`d >= 1`) antidistinguished by **any** finite complex POVM `{F_b}`, merging outcomes by eliminated label gives `M_k = ∑_{b: k(b)=k} F_b ∈ PSD(ψ_k^⊥)` (`k = 0..3`, `∑_{k=0}^3 M_k = I_d`). Set `X_{ij} := ⟨ψ_i | M_j | ψ_i⟩ >= 0` (`X_{ii} = 0`, `∑_{j≠i} X_{ij} = 1`), `s_{ij} := √X_{ij}`, `r_{ij} := |⟨ψ_i|ψ_j⟩|`, and paired overlap products
`a := r_{01} r_{23}`, `b := r_{02} r_{13}`, `c := r_{03} r_{12}`.
Since `M_i|ψ_i⟩ = M_j|ψ_j⟩ = 0`, Cauchy–Schwarz yields
`r_{ij} = |∑_{m ∉ {i,j}} ⟨ψ_i|M_m|ψ_j⟩| <= ∑_{m ∉ {i,j}} s_{im} s_{jm}`.

### 1.2 Theorem U1a: 4-Line Exact SOS Identity (`exact`)
For any bipartition `(i, j | k, l)` of `{0,1,2,3}`, `x >= 0`, `t ∈ [-1, 1]`, and `n_m := ∑_{q≠m} s_{mq}^2`, let `p_1 = s_{ik}s_{jk}`, `q_1 = s_{il}s_{jl}`, `p_2 = s_{ki}s_{li}`, `q_2 = s_{kj}s_{lj}`, `r_1 = s_{ik}s_{jl}`, `t_1 = s_{il}s_{jk}`, `r_2 = s_{ki}s_{lj}`, `t_2 = s_{kj}s_{li}` (noting `p_1 q_1 = r_1 t_1`, `p_2 q_2 = r_2 t_2`). Then
```
(x/2)(n_i n_j + n_k n_l) - T_{ij|kl}(x, t; s)
  = (x/2)[(s_{ij}s_{jk} - s_{kj}s_{lk})^2 + (s_{il}s_{ji} - s_{kl}s_{li})^2
        + (s_{ij}s_{jl} - s_{kl}s_{lj})^2 + (s_{ik}s_{ji} - s_{ki}s_{lk})^2]
  + (x/2)[(s_{ij}s_{ji} - t(t_2 + r_2))^2 + (s_{kl}s_{lk} - t(t_1 + r_1))^2]
  + (x(1-t^2)/2)[(p_1 + q_1) - (p_2 + q_2)]^2
  + (x t^2/2)[(p_1 - q_1)^2 + (p_2 - q_2)^2]
  + (x(1-t^2)/2)[(r_1 - t_1)^2 + (r_2 - t_2)^2] >= 0,
```
verified symbolically in `ℚ[s_{ij}]` (12 variables) inside `verify_universal_4state.py`. Setting `n_m = 1`:
- **`(x, t) = (1, 1)`** on `(0,3|1,2)`, `(0,2|1,3)`, `(0,1|2,3)` gives the exact sharp cuts **`a + b <= 1`**, **`a + c <= 1`**, **`b + c <= 1`** (hence `2a + b + c <= 2`).
- **`(x, t) = (4/9, 1/2)`** summed over all three bipartitions gives the exact sharp cut **`a + b + c <= 4/3`** (attained at the `ℂ^4` witness `|ψ_k⟩ = ((1,1,1,1) - e_k)/√3`, `M_k = |e_k⟩⟨e_k|`, `r_{ij} = 2/3`, `a = b = c = 4/9`).
- Exact `Fraction` vertex enumeration of the 6-vertex SOS polytope `{a >= b >= c >= 0 : a+b <= 1, a+b+c <= 4/3}` maximizes the strictly convex quadratic `Q_α(a,b,c) = a^2+b^2+c^2 + α(ab+bc+ca)` at `α = 3/5`, giving **`5(a^2+b^2+c^2) + 3(ab+bc+ca) <= 5`**.

### 1.3 Theorem U1b: Exact 3-Way PPT Upgrade & Universal Two-Qutrit Bounds (`exact`)
In `cert_ppt18_cuts.json` (15,708 B, built by `build_ppt18_cuts.py`), we certify **7 additional linear cuts** `w_a a + w_b b + w_c c <= rhs` via 3-way tensor splittings `S ⋅ T = T_1 + T_2 + T_3` (`T ∈ ℤ^{3×3×3×3}`) across the three bipartitions `((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))`. Each bipartition certifies `u^T M_{bp} v <= (1/2)(u^T A u + v^T B v) <= t_{bp}` via 5 strictly positive definite integer symmetric matrices (`[[A, -M],[-M^T, B]] > 0` (`18×18`), `Q_1 > 0, Q_2 > 0`, `t_{bp} I - A - Q_1^{T_2} > 0`, `t_{bp} I - B - Q_2^{T_2} > 0` (`9×9`)), with `∑ t_{bp} = S ⋅ rhs`. All **`7 × 15 = 105` integer matrices** pass exact fraction-free Bareiss Sylvester checks over `ℤ` (without entrywise-nonnegative multipliers, valid for all real/complex unit vectors):

- `(3, 2, 2) <= 16001/5000` (exact limit `16/5`)
- `(3, 3, 2) <= 18001/5000` (exact limit `18/5`)
- `(5, 4, 4) <= 6401/1100` (exact limit `64/11`)
- `(5, 5, 4) <= 2501/400` (exact limit `25/4`)
- `(3, 2, 1) <= 3001/1000` (exact limit `3`)
- `(10, 10, 9) <= 4001/310` (exact limit `400/31`)
- `(10, 9, 9) <= 3241/260` (exact limit `162/13`)

Exact `Fraction` vertex enumeration of the resulting **18-vertex** polytope (using strict PD Hessian `(2-α)I_3 + α J_3 > 0` for `α ∈ (-1, 2)`) proves:
1. **`α = 17/25` (exact RHS `1`):** `a^2 + b^2 + c^2 + (17/25)(ab + bc + ca) <= 1`.
   Born-averaging over any four finite-outcome complex Alice POVMs (`E[a^2] = (Tr G^2)^2`, `E[ab] >= Re E[⟨0|1⟩⟨1|3⟩⟨3|2⟩⟨2|0⟩] = Tr(G^4)` — with zero-probability outcomes dropping identically since `⟨u|G|u⟩ = 0 ⇒ G|u⟩ = 0`):
   $$75 (\operatorname{Tr} G^2)^2 + 51 \operatorname{Tr}(G^4) \le 25.$$
   On qutrit spectra `λ_1 >= λ_2 >= λ_3 >= 0` (`∑ λ_i = 1`), we verify symbolically that `3(Tr G^2)^2 + 3α Tr(G^4)` is minimized at equal complementary eigenvalues `(λ, (1-λ)/2, (1-λ)/2)` and is strictly unimodal about `λ = 1/3` (`d(Tr G^4)/dt = (t/2)((3t+1)^2 + 3)` for `λ = 1/3 + t`). Exact rational bracketing yields universal bounds for **every** `4×B` two-qutrit game (all finite complex Alice & Bob POVMs):
   - **`λ_1(G) < 635337 / 1000000 = 0.635337`** (root in `(0.635336, 0.635337)`, strictly below `2/3`; Schmidt coefficient **`s_1 < 0.797081`**). Separating witness: `G = diag(16/25, 9/50, 9/50)` satisfies `s_1 < s_2 + s_3` (`16/25 < 18/25`), yet gives `1.02170431 > 1`.
   - **Universal positive Schmidt rank-3 margin:** **`λ_3(G) > 1247 / 1000000 = 0.001247`** (root in `(0.001247, 0.001248)`, **`s_3 > 0.035312`**). In particular **every `rank(G) <= 2` state fails (`201/200 > 1` at `G = diag(1/2, 1/2, 0)`)**, upgrading Round 4's `<=3`-outcome-Bob exclusion to **all finite-outcome complex Bob POVMs in every dimension `ℂ^d`**.
2. **`α = 11/16` (sharp `ℂ^4` exponent):** `Q_{11/16} <= 9359413939/9354758400 ≈ 1.00049767` (attaining `1` at `ℂ^4` `a=b=c=4/9`), tightening the universal upper bound to **`λ_1(G) < 0.634640`**.
3. **`α = 1` (`f_{C2}`):** `a^2+b^2+c^2+ab+bc+ca <= 693166759/584672400 ≈ 1.18556436` (within `3.8e-4` of the sharp `ℂ^4` value `32/27 ≈ 1.18518519`, which exceeds `1` and thus confirms any proof of `f_{C2} <= 1` in `ℂ^3` *must* use dimension `d = 3`).

*(Note: Pure 4-line SOS `α = 3/5` alone already gives `λ_1(G) < 0.644225 < 2/3`; `a+b+c <= 4/3` alone gives `λ_1(G) < 0.649288`.)*

---

## 2. Status of the 4-Outcome `ℂ^3` Theorem C2 Conjecture (`exact` reduction + `numerical` audit)

### 2.1 Theorem U2: Exact 4-Heron-Triangle Rank-1 Reduction (`exact`)
For four pure states in `ℂ^3` with Gram matrix `G = Ψ^* Ψ` of `rank(G) = 3` and strictly positive kernel vector `u ∈ ker(G)` (`u_i > 0` after ray-phasing; note boundary cases `rank(G) <= 2` and `u_i = 0` coplanar triples are separate), let `W_k := D_u Ψ^* M_k Ψ D_u >= 0` (`(W_k)_{kk} = 0`, `W_k 1 = 0`, `∑_{k=0}^3 W_k = W = D_u G D_u`). Each `W_k` is a `3×3` Hermitian triangle Laplacian on `{0,1,2,3} \ {k}` parameterized by diagonal `d_{k,i} >= 0` (`p_i = ∑_{k≠i} d_{k,i} = u_i^2`) and a single cycle imaginary part `b_k ∈ ℝ` constrained by `4 b_k^2 <= H_k := 2(d_i d_j + d_j d_l + d_l d_i) - (d_i^2 + d_j^2 + d_l^2)`. With `A = d_{01}+d_{10}+d_{23}+d_{32}` (and `B, C` analogously, `A+B+C = ∑ p_i`), `verify_universal_4state.py` verifies symbolically in `ℚ[d_{k,i}, b_k]`:
- `W_k 1 = 0`, `det(W_k) = 0`, all three `2×2` principal minors equal `(H_k - 4 b_k^2)/4`, and all 6 off-diagonals satisfy `2 W_{01} = (A - p_0 - p_1) + 2i(b_2 - b_3)`, `2 W_{23} = (A - p_2 - p_3) + 2i(b_0 - b_1)`, etc.
- In each pairing `x_A = |W_{01}||W_{23}|, x_B, x_C`, each `b_k` enters **strictly one** factor (disjoint variable partition verified symbolically), so `x_A, x_B, x_C` are convex in each `b_k` individually. Since `Q_1(x_A, x_B, x_C)` is convex (`Hess = 2(I_3 + J_3) > 0`) and componentwise nondecreasing on `ℝ_+^3`, `f_{C2} = Q_1 / (p_0 p_1 p_2 p_3)` is **separately convex in each `b_k`**, hence attains its maximum at a rank-1 corner `4 b_k^2 = H_k` (`rank(W_k) <= 1` for all `k`, i.e., a `(1,1,1,1)` Naimark matrix `A ∈ ℂ^{4×4}`, `diag(A) = 0, A u = 0`, unit rows).

### 2.2 Numerical Audit of `f_{C2} <= 1` and Sharper `ℂ^3` Inequalities (`numerical`, **OPEN** for exact proof)
Archived in `results/c2_4outcome_audit.json` (`seed = 202605`, `127.97s`):
- **Rank-1 Heron sign orbits (900 BFGS restarts, 300 per `S_4`-inequivalent orbit):**
  - `(+,+,+,+)`: `max f_{C2} = 0.9999998235` (`excess = -1.77e-7`)
  - `(+,+,+,-)`: `max f_{C2} = 0.9999999064` (`excess = -9.36e-8`)
  - `(+,+,-,-)`: `max f_{C2} = 0.9999999612` (`excess = -3.88e-8`)
- **Direct POVM Stinespring BFGS audit (`120` rank-`(1,1,1,1)` + `80` rank-`(2,1,1,1)` restarts per inequality, with explicit `|⟨m_k|ψ_k⟩| < 1e-10` assertions):**
  - `f_{C2} = sp2 + sab - 1`: `r1111_max = -1.044e-11`, `r2111_max = -1.194e-11`
  - `simple = 3 sp2 + sadj - 2 sr2 + 1` (conjectured `⇒ Tr(G^2) <= (6+√15)/21 ≈ 0.470142`): `r1111_max = -2.425e-13`, `r2111_max = -7.683e-14`
  - `pure28 = 28 sp2 + 11 sadj - 19 sr2 + 10` (conjectured `⇒ Tr(G^2) <= 5/12`, `λ_1 <= (2+√2)/6 ≈ 0.569036`): `r1111_max = -3.553e-14`, `r2111_max = -1.066e-14`
  - `exact31 = 31 sp2 + 2 sab + 12 sadj - 21 sr2 + 11` (conjectured `⇒ λ_1 <= 0.563404`): `r1111_max = -2.309e-14`, `r2111_max = -1.066e-14`
- **4-Qubit PPT relaxation on fixed `u` (`H_i = {z ∈ ℂ^4 : z_i = 0, z ⋅ u = 0}`, masks `[0, 3, 5, 6]`):**
  - `16×16` real symmetric (`n_samples = 60` aggregate archived in `results/c2_4outcome_audit.json`, constructed in `povm_search_r5.py` from 1 extreme boundary seed plus 59 random positive `u` vectors; individual vectors are not serialized in the JSON): `min = 0.9999999982`, **`max = 1.0000000163`** (`excess = +1.63e-8`, solver tol — zero relaxation gap!).
  - `32×32` real-embedded complex-phase Hermitian (`15` samples across random `(u, φ_1, φ_2, φ_3)`, with both exact product-state expectation identity and trace sign explicitly asserted): `min = 0.9999999413`, **`max = 0.9999999947`** (`excess = -5.28e-9`).
- **Obstruction note:** An exact `ℂ^3` proof of `f_{C2} <= 1` for 4-outcome Bob remains open (degree-4 Putinar SOS in `d_{k,i}` failed to close due to degree-6 determinant structure; `f_{C2} <= 1` via 3D `u`-branch-and-bound on the 4-qubit PPT relaxation is left for future work). All universal Round 5 state bounds use **only** the `exact` all-dimension Theorem U1 above.

---

## 3. Three Elementary Exact Shared-Ray Exclusion Theorems (`exact`)

Verified symbolically over `ℚ` in `verify_universal_4state.py`, valid for **all** `ℂ^3` states (pure/mixed, including rank-deficient) and **all** finite-outcome complex Alice & Bob POVMs:

- **Elementary 3-line bound (`∑_{i<j} r_{ij}^2 <= 3` in all `ℂ^d`):** For `R = ∑_{i=0}^3 |ψ_i⟩⟨ψ_i|` and any unit `|v⟩`, `1 = ∑_k ⟨v|M_k|v⟩ <= ∑_k (1 - |⟨v|ψ_k⟩|^2) = 4 - ⟨v|R|v⟩`, so `0 <= λ_j(R) <= 3` with `Tr(R) = 4`. By convexity of `x^2`, `4 + 2 ∑_{i<j} r_{ij}^2 = Tr(R^2) <= 3^2 + 1^2 = 10`, hence `∑_{i<j} r_{ij}^2 <= 3`.
- **Theorem S2 (Single shared ray + 3-ray orthogonal cycle):** If two finite complex Alice POVMs share a rank-1 ray `|v⟩` (any positive weights), then on words repeating `|v⟩` the merged 3-state Caves–Fuchs–Schack inequality Born-averages (whenever `g_v = ⟨v|G|v⟩ > 0`) to `2⟨v|G^2|v⟩/g_v + 2⟨v|G^3|v⟩/g_v + Tr(G^2) <= 1`.
  - If `rank(G) <= 2` (`λ = (1-q, q, 0)`): `2q + 2q^2 + q^2 + (1-q)^2 = 1 + 4q^2 > 1` for `q > 0` (contradiction!), forcing `G|v⟩ = 0` (which is itself already ruled out by Thm U1b).
  - If `rank(G) = 3`: `G >= λ_3 I` and `Tr(G^2) >= λ_3^2 + (1-λ_3)^2/2` give **`7 λ_3^2 + 2 λ_3 - 1 <= 0`**, so **`λ_3(G) < 261204/1000000 ≈ 0.261204`** (`(2√2 - 1)/7`). In particular `G = I_3/3` fails (`11/9 > 1`).
  - **Corollary (3 mutually orthogonal shared rays):** Multiplying by `g_i` and summing over `i = 0,1,2` gives `3 Tr(G^2) + 2 Tr(G^3) <= 1`, contradicting `>= 1 + 2/9 = 11/9 > 1` for every density matrix `G` ⇒ **`W = ∅`**.
- **Theorem S1 (Two-shared-ray star — 10D complex / 5D real projective + ∞-dim non-projective):** Suppose `A_0` contains `{e_0, e_1, e_2}` (any positive weights), `A_1` contains weight-1 `|e_2⟩⟨e_2|` (plus any POVM summing to `P_{01}`), `A_2` contains weight-1 `|e_0⟩⟨e_0|` (plus any POVM summing to `P_{12}`), and `A_3` is **any** finite complex POVM. Averaging the S2 constraints for `e_0, e_2` (`s = (1-g_1)/2`) gives `2s(4s - 1) <= 0 ⇒ g_1 >= 1/2`. The closed-form conditional Born average `E[∑_{i<j} r_{ij}^2]` on `(e_1, u ∈ P_{01}, v ∈ P_{12}, w ∈ A_3)` has strictly positive coefficients on every monomial in `(g_0, g_1, g_2, |G_{01}|^2, |G_{12}|^2, |G_{02}|^2)`. Dropping off-diagonals (`a = g_1 >= 1/2, p = g_0 g_2 <= (1-a)^2/4`), `9 N - 28(a + p)` has `p`-coefficient `-19 - 18a < 0` and at `p = (1-a)^2/4, a = 1/2 + t` is a polynomial in `t` with 3 strictly positive terms and constant `0` ⇒ **`E[∑ r_{ij}^2] >= 28/9 > 3`** ⇒ **`W = ∅`**.
- **Theorem S3 (Disjoint orthogonal shared rays — 6D complex + ∞-dim non-projective):** Suppose `A_0, A_1` share weight-1 `|e_0⟩⟨e_0|` (`P = P_{12}`) and `A_2, A_3` share weight-1 `|e_2⟩⟨e_2|` (`Q = P_{01}`). Again `g_1 >= 1/2`. Setting `A = G^{1/2} P G^{1/2}, B = G^{1/2} Q G^{1/2}`, conditional Born averaging on `(u, u', w, w')` gives `E[(a+b+c)^2] >= (Tr(A^2)Tr(B^2) + 2(Tr AB)^2 + 4 Tr(A^2 B^2) + 2 Tr(ABAB))/(g_P g_Q)^2`. Using `Tr(A^2 B^2) = ‖AB‖_F^2 >= Tr(ABAB) >= (Q G P G Q)_{11}^2 >= g_1^4`, the polynomial `9[(a^2+u^2)(a^2+v^2) + 8a^4] - 17(a+p)^2` has `p`-part `-8p^2 - (18a^2 + 34a)p <= 0`, and at `p = (1-a)^2/4, a = 1/2 + t` has 4 strictly positive terms and constant `0` ⇒ **`E[(a+b+c)^2] >= 17/9 > 16/9`**, contradicting `a + b + c <= 4/3` (Thm U1a) ⇒ **`W = ∅`**.

---

## 4. Wider Projective & Non-Projective Clustered POVM Local Rigidity Around Hesse (`exact`)

All proofs in `verify_hesse_povm_local.py` run in exact `ℚ(√3)` and `ℚ(√3)[i]` arithmetic (`10/10` negative controls rejected, valid for all pure/mixed states and all finite complex Bob POVMs):

1. **Theorem A-R5 (Full 24D projective rigidity via Procrustes gauge):** Minimizing `F(U, Φ) = ∑_{x=0}^3 ‖U^* B'_x Φ_x - B_x‖_F^2` over the compact group `U(3) × U(1)^{12}` yields `(B_x^* B'_x)_{jj} >= 0` and exact anti-Hermitian gauge conditions `∑_{x=0}^3 K_x = 0`, `diag(B_x^* K_x B_x) = 0` (`x = 0..3`) with **zero gauge projection error (`C_err == 0`)** and exact isotropic Gram matrices `L_D^T L_D = 36 I_8`, **`L_K^T L_K = 27 I_{16}`** (`7.1×` Round 4's `3.803`), `L_D^T L_K = 0`. Moreover `Z_p` is verified Clifford-invariant across all 72 orbit elements, with exact 72-orbit average `(1/72) ∑ Q_{trM2, g} = (43/96) I_{16}` and Weyl-block averages `<= 632/1000` (vs single-word `1726/1000`, min `-293/1000`). Using the exact concave-quadratic Weyl-block sum bound:
   - **`0 < r = √(∑_{x=0}^3 ‖U_x - I‖_F^2) <= ρ_A = 23/500 = 0.0460` ⇒ `W(A') = ∅`** (`k_ratio <= 0.9833 < 1`).
   - **Corollary A1-R5 (unaligned arbitrary quadruples):** Because Procrustes *shrinks* `r` (eliminating Round 4's `7.5×` canonicalization inflation!), **`max_{x,j} ‖P'_{x,j} - P_{x,j}‖_F <= d_{0,A} = 187/10000 = 0.0187`** (not unitarily equivalent to Hesse) ⇒ `W(A') = ∅` (**`18.7×` wider** than Round 4's `1/1000`).
   - **Corollary A2-R5 (unaligned single-basis Frobenius radius):** `max_x ‖B'_x - B_x‖_F <= 23/1000 = 0.0230` ⇒ `W(A') = ∅`.

2. **Theorem B-R5 (6D single-moving-basis `{M_0, M_1, M_2, B_3}` around `M_3`):** Using the exact `ℚ(√3)[i]`-orthogonal off-diagonal Hermitian basis `O_6` of `{K_3 ∈ su(3) : diag(M_3^* K_3 M_3) = 0}` (`L_{K3}^T L_{K3} = 18 I_6`), single-slot `6×6` `LDL^T` bounds (with exact zero cubic matrix remainder `R_x^{(3)} = 0` on fixed bases `x ≠ x_0`), 28 exact `ℚ(√3)` sparse LP duals, and the rank-2 trace sharpening `3 Tr(S~_{x_0}) <= 2 + √(2/3) ‖D_3‖_F`:
   - **`0 < ‖U_3 - I‖_F <= ρ_{B3} = 8/125 = 0.0640` ⇒ `W = ∅`** (`kr_ub = 0.9552 < 0.9995`, **`7.1×` wider** than Round 4's `0.009`).
   - **Corollary B1-R5:** `max_j ‖P'_{3,j} - P_{3,j}‖_F <= 261/5000 = 0.0522` (and `B_3 ≠ M_3` mod phases) ⇒ `W = ∅`.

3. **Theorem P-R5 (All-outcome, all-rank, weight-independent non-projective clustered POVMs):** Let `A' = (E_0, E_1, E_2, E_3)` be **any** four finite-outcome complex POVMs on `ℂ^3` (arbitrary outcome counts `m_x >= 3`, arbitrary ranks `1, 2, 3`, and **no minimum weight floor `w_min = 0`**). Suppose every nonzero rank-1 spectral component `w_{x,a,r}|u_{x,a,r}⟩⟨u_{x,a,r}|` (`w > 0`) lies within Frobenius projector distance **`δ_0 = 33/50000 = 0.00066`** of some Hesse projector `|b_{x,j}⟩⟨b_{x,j}|`.
   - *Proof ingredients (independently stress-tested on 1,000 random complete POVMs down to `w = 10^{-7}`, all ratios `<= 1.000000`):* (i) By Theorem U1b (`λ_3(G) > 0.001247 > 0`), every nonzero spectral component has strictly positive Born probability. (ii) Completeness forces all 12 clusters `C_{x,j}` nonempty (`δ_0 < √(1/2) < √(2/3)`). (iii) Exact variance identity `I_3 = V_x V_x^* + Σ_x` (`Σ_x >= 0, Tr Σ_x <= 3 s_max^2`) defines exact unitary polar basis `B''_x = (I_3 - Σ_x)^{-1/2} V_x` with `‖b''_{x,j} - v_{x,j}‖_2 = O(s~^2)`. (iv) Phase-invariant orthogonal deviations `η~_{x,i} = (I - |b''_{x,j}⟩⟨b''_{x,j}|) u~_{x,i}` (`⟨b''|u~⟩ = |α| >= 0`, `s~ = max ‖η~‖_2`) satisfy an exact phase-alignment lemma `‖u - b^‖_2 <= c'_ph s~` and mean bound `‖(1/W_{x,j}) ∑ w_i |α_i| η~_i‖_2 <= (c_pol + 1)(c'_ph)^2 s~^2`. (v) For every one of the **12 Hesse rays**, `verify_hesse_povm_local.py` verifies over `ℚ(√3)` that the 24 split-ray functionals `c_{g,x} = R_{g,x} H_g b_{x,j}` sum to `0` and split into `6` norm-`1` (`G_1 = (3/2) I_4`) plus `18` norm-`√(2/3)` (`G_2 = 3 I_4`) vectors, proving `∑_{g ∈ S_{x,j}} (-2 Re⟨c_{g,x}|d⟩)_+ >= (3/2 + (3/2)√6) ‖d‖_2 > 5.1742 ‖d‖_2`. (vi) Choosing the geodesic unitary `W(b''_{x,j} → u~_{x, i(g,x)})` minimizing `2 Re⟨c_{g,x}|η~_{x,i}⟩` yields `q <= C_quad q^2` with **`C_quad ⋅ q_ap = 0.9818 < 1`**, forcing `q = 0 ⇒ D = 0` (`G = I_3/3`), `K = 0` (`B''_x = B_x`), `s~ = 0` (`u_{x,i} = b_{x,j}` up to a single global `U ∈ U(3)`). No coarse-grained rank `>= 2` Hesse effect is viable either (verified explicitly via `⟨b_{0,2}|H_0|b_{0,2}⟩ = 1 > 0`).
   - **Corollary P-split (linear cusp for fixed-Hesse single-ray splitting):** At `G = I_3/3`, `c_lin = c_split_lb / 216 = 0.023955` and `c_quad = 10.5837` in `‖H_0‖_F = 2` scaling (equivalently `c_lin / 2 = 0.011977` in the `‖H‖_F = 1` Frobenius cone-distance convention of §6, cleanly below the empirical slope `0.1336`!).

---

## 5. New Global Continuous Exact 4-Basis Rigidity Theorems (`exact`)

All certificates below use the **exact Yakubovich S-lemma**: if `H_t` is Hermitian `3×3`, `λ_t >= 0`, `v_c ≠ 0`, and `‖v_c‖^2 H_t + λ_t (v_c v_c^* - r^2 ‖v_c‖^2 I_3) > 0`, then for **every** complex unit vector `u ∈ v(p)^⊥` with `sin^2 θ(v(p), v_c) <= r^2`, we have `|⟨w_c|u⟩|^2 <= r^2` and hence `⟨u|H_t|u⟩ >= 0`. Real symmetric `H_t` have identical real and complex spectra, so every real certificate excludes **all complex states `G`** (including rank-deficient: if `⟨ψ_x|G|ψ_x⟩ = 0`, then `G ∈ PSD(ψ_x^⊥)` directly gives `Tr(H_t G) >= 0`!) and **all finite complex Bob POVMs**.

### 5.1 Four Exact Global Real 3D/4D Families (`verify_real4d_global.py` + `cert_real4d_global.json.gz`, 1,685,169 B)
Pure `ℤ`/`Fraction` arithmetic (zero `√`, zero trig, zero `π`). Uses the exact `2O` octahedral quotient `O = O(1, x, y, z)` on `[-7/16, 7/16]^3, |x|+|y|+|z| <= 1` (verified via all 24 `det=+1` signed permutation lifts, 256-point Euler–Rodrigues homomorphism check, and `(23/16)^2 = 529/256 > 2`) plus exact half-angle tangent `R_z(u), R_y(v)` matrix identities (`S_1, S_2, S_z, P_rot`):

| Family | Dim | Definition (all `θ ∈ ℝ`, all `O ∈ O(3)`) | Root Box (`den=16`) | `X` | `D` | `S` | Unique Certs | Shared Rays (generic) |
|---|---:|---|---|---:|---:|---:|---:|---|
| `R3_cab` *(key kept)* | 3 | `{I, O_trig, O, D_1 O}` (`O_trig` Helmert/trigonal, cols `(1,1,1)/√3,(1,-1,0)/√2,(1,1,-2)/√6`, `∑ O_{ij}^4 = 4/3 ≠ 11/9`) | `[-7,7]^3` | 0 | 582 | 581 | 579 | **0** (all 12 distinct) |
| `R4_d1` | 4 | `{I, R_z(θ), O, D_1 O}` (strictly extends R4 `R1` at `θ=π/4`) | `[0,7]^2×[-7,7]^2` | 12 | 1,078 | 1,089 | 1,050 | 1 (`e_2` in `B_0, B_1`) |
| `R4_cyc` | 4 | `{I, R_z(θ), O, C_3 O}` (`C_3` cyclic perm, **no reflection**) | `[0,16]×[-7,7]^3` | 27 | 2,946 | 2,972 | 2,890 | 1 (`e_2` in `B_0, B_1`) |
| `R4_zy_diag` | 4 | `{I, R_z(θ) R_y(θ), O, D_1 O}` | `[0,16]×[-7,7]^3` | 180 | 9,912 | 10,091 | 9,600 | **0** (all 12 distinct) |

*(Note on `R3_cab` naming: the JSON key `"R3_cab"` in `cert_real4d_global.json.gz` is retained for certificate compatibility, while the fixed basis `O_trig` is the Helmert/trigonal orthogonal basis with normalized columns `(1,1,1)/√3, (1,-1,0)/√2, (1,1,-2)/√6`, fourth moment `∑ O_{ij}^4 = 4/3` — distinct from Cabello's optimal real-analogue matrix `(1/3)[[1,-2,-2],[2,-1,2],[2,2,-1]]`, which has `∑ O_{ij}^4 = 11/9`.)*

Every family yields **`W = ∅` globally (`14,518` exact `D`-leaves, `14,119` unique certs, `10/10` negative controls rejected)**.

### 5.2 Two Exact Global Complex Non-Hadamard Families Completing *Any* Qutrit MUB Triple (`verify_complex4d_global.py` + `cert_complex4d_global.json.gz`, 3,842,022 B)
First verifies **Lemma MUB3** (5-line proof: any qutrit MUB triple reduces via unitary equivalence to `{I, F_0, A_2}` where `u + v^* + u^* v = 0`, `|u|=|v|=1`, product `u v^* (u^* v) = 1 ⇒ u, v ∈ {1, ω, ω^2}` with `a + b ≢ 0 mod 3`, giving `M_2` or `M_3`, swapped by antiunitary complex conjugation), plus exact nonexistence of `3×3` real Hadamard matrices (`±1 ± 1 ± 1 ≠ 0`), exact `Z, P⋅conj, F_0^2, X` stabilizer actions, and `tan(π/12) = 2 - √3 < 9/32` (`(55/32)^2 = 3025/1024 < 3`):

| Chart / Family | Dim | Definition (all `a ∈ ℝ`, all `O ∈ O(3)`) | Root Box (`den=32`) | `X` | `H` | `D` | `S` | Unique Certs | Conclusion |
|---|---:|---|---|---:|---:|---:|---:|---:|---|
| `C3_OM3_w1` | 3 | `{M_0, M_1, M_2, O M_3}`, `O(1,x,y,z)` | `[-32,32]^3` | 0 | 299 | 8,684 | 8,982 | 7,814 | Unique viable: `O M_3 ~ M_3` |
| `C3_OM3_x1` | 3 | `{M_0, M_1, M_2, O M_3}`, `O(w,1,y,z)` | `[-32,32]^3` | 0 | 575 | 11,662 | 12,236 | 10,254 | (`O ∈ ±S_3`), `W = {I_3/3}` |
| `C4_dsym_SO3` | 4 | `{M_0, M_1, M_2, diag(1, e^{ia}, e^{-ia}) O}` | `[0,9]×[-14,14]^3` | 6 | 0 | 900 | 905 | 898 | **`W = ∅`** everywhere |

Every `H`-leaf (874 total, covering all exact `±S_3` representatives `(0,0,0), (1,1,1), (-1,-1,-1)` in `w1` and `(1,1,1), (-1,1,1), (0,-1,0), (0,0,-1)` in `x1`) is certified strictly inside Theorem B-R5's ball `‖U_3 - I‖_F <= 8/125 = 0.064`. All `x ∈ {0,1,2}` `2×2` Hermitian PD checks run over exact `ℤ[√3][i]`; all `x = 3` S-lemma `3×3` Hermitian PD checks run over pure `ℚ[i]`. (`10/10` negative controls rejected.)

---

## 6. 100%-Logged Non-Projective POVM Search & Joint `4×10`/`4×11` Hunt (`negative search`)

Objective convention: exact Frobenius cone-distance infeasibility
$$\tau_F(A) = \min_{G \ge 0,\; \operatorname{Tr} G = 1}\; \max_{w}\; \min_{S_x \in \operatorname{PSD}(u_{x,w_x}^\perp)} \Bigl\|\sum_{x=0}^3 S_x - G\Bigr\|_F = \min_G \max_w \max_{\substack{H \in K(w)^*\\ \|H\|_F \le 1}} -\operatorname{Tr}(H G).$$
Exact SOCP (`1 SOC(10) + 4 SOC(4)`) + cutting-plane master with analytic Danskin–Stinespring Riemannian subgradient (`povm_search_r5.py`).
- **Gradient & positive controls (`results/povm_search_r5.json`):** Central finite difference (`ε = 10^{-6}`, infeasible test word `t_0 = 0.237295`): `fd = 0.01169459`, `analytic = 0.01169523`, **`rel_err = 5.50e-5`**. Exact Hesse MUB control: **`hesse_tau_ub = 2.70e-11`**.
- **Strict vs. soft feasibility:** Every endpoint is verified over **all** words (`tol = 10^{-10}`, `|τ_ub - τ_lb| <= 3e-6`, `max_comp_err <= 2.68e-15`). `strict` enforces `min_w >= w_min` AND `max_ov <= ov_max` with **zero slack**; `soft` allows `±0.01` hinge slack.

### 6.1 Seventeen Non-Projective & Real Families (`results/povm_search_r5.json`, `73.39s`)

| Family | Dims | Field | `w_min` | `ov_max` | Init | Strict Valid | Best Strict `τ_lb` (`τ_ub`) | Strict `min_w` / `max_ov` | Best Soft `τ_lb` (`max_ov`) | `max_comp_err` |
|---|---|---|---:|---:|---|---:|---|---|---|---:|
| `C_3334_ov95` | `[3,3,3,4]` | `ℂ` | 0.05 | 0.95 | near_hesse | 10/10 | `0.040947` (`0.040949`) | `0.6130 / 0.3737` | same | `2.68e-15` |
| `C_3334_ov85` | `[3,3,3,4]` | `ℂ` | 0.05 | 0.85 | near_hesse | 10/10 | `0.043139` (`0.043140`) | `0.1037 / 0.4026` | same | `2.29e-15` |
| `C_3334_ov65` | `[3,3,3,4]` | `ℂ` | 0.05 | 0.65 | random | 10/10 | `0.065924` (`0.065924`) | `0.1925 / 0.5180` | same | `2.34e-15` |
| `C_3334_ov50` | `[3,3,3,4]` | `ℂ` | 0.05 | 0.50 | random | 9/10 | `0.075994` (`0.075995`) | `0.6362 / 0.2989` | same | `2.29e-15` |
| `C_3335_ov85` | `[3,3,3,5]` | `ℂ` | 0.05 | 0.85 | near_hesse | 7/8 | `0.059875` (`0.059876`) | `0.4457 / 0.7260` | same | `2.61e-15` |
| `C_3336_ov85` | `[3,3,3,6]` | `ℂ` | 0.05 | 0.85 | near_hesse | 7/8 | `0.054958` (`0.054959`) | `0.2403 / 0.8469` | `0.052913` (`0.8503`) | `2.12e-15` |
| `C_3344_ov85` | `[3,3,4,4]` | `ℂ` | 0.05 | 0.85 | near_hesse | 6/8 | `0.048138` (`0.048141`) | `0.0923 / 0.8495` | `0.036190` (`0.8503`) | `2.31e-15` |
| `C_3444_ov85` | `[3,4,4,4]` | `ℂ` | 0.05 | 0.85 | random | 6/6 | `0.090181` (`0.090182`) | `0.4945 / 0.4440` | same | `1.95e-15` |
| `C_4444_ov85` | `[4,4,4,4]` | `ℂ` | 0.05 | 0.85 | random | 8/8 | `0.091956` (`0.091957`) | `0.3250 / 0.8473` | same | `1.92e-15` |
| `C_4444_ov65` | `[4,4,4,4]` | `ℂ` | 0.05 | 0.65 | random | 6/8 | `0.104210` (`0.104210`) | `0.4645 / 0.4253` | `0.096618` (`0.6505`) | `2.10e-15` |
| `C_4445_ov85` | `[4,4,4,5]` | `ℂ` | 0.05 | 0.85 | random | 6/6 | `0.105135` (`0.105136`) | `0.3631 / 0.8483` | same | `2.01e-15` |
| `C_5555_ov85` | `[5,5,5,5]` | `ℂ` | 0.05 | 0.85 | random | 4/4 | `0.117251` (`0.117252`) | `0.2497 / 0.8079` | same | `2.17e-15` |
| `C_6666_ov85` | `[6,6,6,6]` | `ℂ` | 0.05 | 0.85 | random | 4/4 | `0.163706` (`0.163706`) | `0.1676 / 0.8077` | same | `2.04e-15` |
| `R_3333_onb` | `[3,3,3,3]` | `ℝ` | 0.99 | 0.01 | random | 14/14 | `0.049944` (`0.049944`) | `1.0000 / 0.0000` | same | `1.99e-15` |
| `R_3334_ov85` | `[3,3,3,4]` | `ℝ` | 0.05 | 0.85 | random | 10/10 | `0.060485` (`0.060486`) | `0.4810 / 0.8474` | same | `1.99e-15` |
| `R_3336_ov85` | `[3,3,3,6]` | `ℝ` | 0.05 | 0.85 | random | 4/6 | `0.104596` (`0.104596`) | `0.0630 / 0.7004` | `0.097033` (`0.8600`) | `1.81e-15` |
| `R_4444_ov85` | `[4,4,4,4]` | `ℝ` | 0.05 | 0.85 | random | 3/6 | `0.126405` (`0.126406`) | `0.2340 / 0.84825` | `0.106730` (`0.8532`) | `2.25e-15` |

### 6.2 Fixed-Hesse Split-Ray Linear Cusp Curve & Covariant / Rank-2 Controls (`results/povm_search_r5.json`)
Splitting `|b_{3,0}⟩` of exact Hesse into `cos θ |b_{3,0}⟩ ± sin θ |b_{3,1}⟩` with exact weights `1/(2 cos^2 θ)` and `1 - tan^2 θ` (`comp_err <= 5.77e-16`):

| `θ` (rad) | `0.02` | `0.05` | `0.10` | `0.15` | `0.20` | `0.30` | `0.40` | `0.50` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `sin θ` | 0.019999 | 0.049979 | 0.099833 | 0.149438 | 0.198669 | 0.295520 | 0.389418 | 0.479426 |
| `τ_lb` | 0.002672 | 0.006699 | 0.013455 | 0.020241 | 0.026338 | 0.036943 | 0.045767 | 0.052744 |
| `τ_lb / sin θ` | **0.133587** | **0.134045** | **0.134770** | **0.135448** | **0.132574** | **0.125010** | **0.117526** | **0.110015** |

- Regular-tetrahedron 4-outcome POVMs (`w = 3/4`): 30 random complex `U(3)` copies `min τ_lb = 0.143979`; 30 random real `O(3)` copies `min τ_lb = 0.196758`; Clifford-Hesse rotated `{I, F_0, P F_0, P^2 F_0}` `τ_lb = τ_ub = 0.223271`.
- Rank-2 coarse-grained Hesse effect `E_{3,0} = (1-ε)|b_0⟩⟨b_0| + ε|b_1⟩⟨b_1|`: `τ_F(seed, I_3/3) = 0.063675` for every `ε ∈ {0.01, 0.05, 0.20}` (independent of `ε > 0` since `range(E_{3,0}) = span{b_0, b_1}`).

### 6.3 Targeted Joint `4×10` / `4×11` Non-Projective Search (`results/joint_4x10_11.json`, `295.22s`, `w_min = 0.05, ov_max = 0.90`)

| Dims | `B_bob` | Words | Sample Best Strict `τ_lb` (16 trials) | Best Indiv. Antidist. Words | 6×40 Stinespring Best Strict `τ_lb` (`max_ov`) | Best Soft `τ_lb` (`max_ov`) | Zero-Error Found |
|---|---:|---:|---:|---:|---|---|---|
| `[3,3,3,4]` | 10 | 108 | `0.050874` | `85/108` (`78.70%`) | `0.032897` (`0.7527`) | `0.025040` (`0.9025`) | No |
| `[3,3,3,4]` | 11 | 108 | `0.049045` | `85/108` (`78.70%`) | `0.051673` (`0.2627`) | same | No |
| `[3,3,4,4]` | 10 | 144 | `0.065488` | `107/144` (`74.31%`) | `0.035401` (`0.8903`) | same | No |
| `[3,3,4,4]` | 11 | 144 | `0.069691` | `112/144` (`77.78%`) | `0.047633` (`0.8856`) | `0.041173` (`0.9064`) | No |
| `[4,4,4,4]` | 11 | 256 | `0.106842` | `200/256` (`78.12%`) | `0.066483` (`0.6971`) | `0.033409` (`0.9060`) | No |

*(Because `τ_F(A) > 0` already forbids even an unlimited-size `B = ∞` Bob library, no strictly distinct non-projective `4×10` or `4×11` game was found.)*

---

## 7. Exact Verification & Replay

All exact verifiers run on stock macOS Python 3.9.6 (standard library only, sandboxed, assertions enabled; all 4 explicitly reject `python3 -O` / `PYTHONOPTIMIZE`):

```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/rigidity4
bash verify_all.sh
```

Individual verifier replay commands:
- `python3 -B verify_universal_4state.py` (`0.09s`, 10/10 negative controls)
- `python3 -B verify_hesse_povm_local.py` (`14.75s`, 10/10 negative controls)
- `python3 -B verify_real4d_global.py` (`16.03s`, 10/10 negative controls)
- `python3 -B verify_complex4d_global.py` (`98.40s`, 10/10 negative controls)

**Files in `round5/rigidity4/` (`SHA256SUMS`):** `REPORT.md`, `verify_all.sh`, `verify_universal_4state.py`, `verify_hesse_povm_local.py`, `verify_real4d_global.py`, `verify_complex4d_global.py`, `build_ppt18_cuts.py`, `build_real4d_cert.py`, `build_complex4d_cert.py`, `povm_search_r5.py`, `cert_ppt18_cuts.json`, `cert_real4d_global.json.gz`, `cert_complex4d_global.json.gz`, `results/c2_4outcome_audit.json`, `results/povm_search_r5.json`, `results/joint_4x10_11.json`.
