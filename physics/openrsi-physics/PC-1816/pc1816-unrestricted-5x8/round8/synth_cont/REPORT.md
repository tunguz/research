# PC-1816 Round 8 (`synth_cont`): Continuous & Alternating Synthesis Outside Discrete Libraries

**Track:** `round8/synth_cont/` (Tier 1.1b — continuous & alternating two-qutrit zero-error game synthesis)  
**Owner:** `proj13`  
**Status:** Complete — **no `< 45` game discovered (`0` alarms across `409` runs)**; global existence of a two-qutrit zero-error game with `|X|·|Y| < 45` remains **OPEN** (`Cabello 5×9 = 45`, `R = 33` `[literature]`).  
**Verification command (sandboxed, stock Python 3.9.6, stdlib-only):**
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/synth_cont
bash verify_all.sh
```

---

## 1. Convention & Claim-Label Policy

- **Steered-effect notation (unambiguous transpose):** For a normalized pure two-qutrit state $|\Psi\rangle = \sqrt{3}(S \otimes I_3)|\Phi_3\rangle = \sum_{j,k} S_{jk}|j\rangle_A|k\rangle_B$ with $\operatorname{Tr}(S S^\dagger) = 1$, Alice marginal $G = \operatorname{Tr}_B|\Psi\rangle\langle\Psi| = S S^\dagger \succeq 0$ ($\operatorname{Tr} G = 1$, reducing to $S = I_3/\sqrt{3}, G = I_3/3$ at $|\Phi_3\rangle$), Alice rank-1 POVM effects $E_{x,a} = w_{x,a}|u_{x,a}\rangle\langle u_{x,a}|$ ($\sum_a E_{x,a} = I_3$), and Bob rank-1 POVM effects $F_{y,b} = \tilde{w}_{y,b}|v_{y,b}\rangle\langle v_{y,b}|$ ($\sum_b F_{y,b} = I_3$), the transposed effect is $F_{y,b}^T = \tilde{w}_{y,b}|v_{y,b}^*\rangle\langle v_{y,b}^*|$ (storing steered vectors $r_{y,b} = v_{y,b}^*$). Zero probability is:
  $$P(a,b \mid x,y) = \operatorname{Tr}\!\big((E_{x,a} \otimes F_{y,b})|\Psi\rangle\langle\Psi|\big) = \operatorname{Tr}\!\big(E_{x,a}\, S F_{y,b}^T S^\dagger\big) = w_{x,a}\tilde{w}_{y,b}\, \big|u_{x,a}^\dagger S\, v_{y,b}^*\big|^2 = 0.$$
  Normalized zero-amplitude residuals divide by $\|S\|_2$ on unit vectors $u_{x,a}, v_{y,b}$ so small POVM weights cannot mask nonzero amplitudes.
- **Claim labels:** Every result below carries one of `[exact]` (zero-float arithmetic over `ℤ`, `ℚ`, `ℚ(ω)`, or `ℚ(ω)[z, z⁻¹]` replayed by `verify_synth_r8.py`), `[numerical]` (float64 optimization / Jacobian / CG), `[negative search]` (non-exhaustive search finding no `< 45` game), or `[literature]`.
- **Strict zero-slack thresholds:** A configuration is `strict_valid` iff `w_min >= 0.05`, `ov_max <= 0.90` (within each POVM), `comp_err <= 1e-12`, and (for variable-state runs) smallest Schmidt coefficient `s_3 > 1e-3`. Runs violating any threshold are reported separately as `soft`.

---

## 2. Executive Summary

| Component | Label | Outcome | Artifact / Verifier |
|---|---|---|---|
| **4 exact record games** (`Cabello 5×9`, `F7 7×7`, `Real 5×11`, `Titov 4×12`) | `[exact]` | Re-verified with zero floats (`ℚ(ω)` / `ℚ`): exact completeness + `0/243`, `0/2,187`, `0/243`, `0/81` uncovered words | `verify_synth_r8.py` `[2/5]` |
| **Theorem S1 (Skew-orthogonality dichotomy at `G ≻ 0`)** | `[exact]` | Bipartite `C₄`-freeness holds for ALL full-rank `G ≻ 0` (symbolic cofactor identity), YET `3×3` overlap matrices unlock **all `{0,1,2,3,4,5,6}` zero counts** (`15` invertible masks vs `4` unitary `{0,1,4,6}` masks), with explicit `ℚ` witnesses for every `z ∈ {0..6}` passing `G ≻ 0`, Heron `(i)` `Tr(G²) < 1/2`, and `Thm C2`; `M₅(1/2)` also passes `T5(k)` for all `k ≥ 2`. Exact `5×8` single-Bob max-word-kill table jumps `z=2: 65`, `z=3: 76`, non-unitary `z=4: 90` (vs unitary `65`), `z=5: 90`. | `verify_synth_r8.py` `[3/5]`, `results/deform_and_skew_r8.json` |
| **Theorem S2 (Symbolic continuous phase families)** | `[exact]` | Over `ℚ(ω)[z, z⁻¹]` (`|z|=1`): **`F7(z)`** (`z³ ≠ 1`) preserves all 7 ONBs, all `3` deg-7 & `12` deg-4 special lines, and `5` four-outcome trine POVMs covering `1,647/2,187` (`540` uncovered) identically in `z`; **`Cab(z)`** preserves 15 deg-3 lines identically, interpolating `Cabello 5×9` (`z = -1`, 15 rays, 18 deg-3 lines) ↔ `Titov 4 MUBs` (`z = ω`, 12 rays, 9 deg-4 lines). | `verify_synth_r8.py` `[4/5]`, `results/deform_and_skew_r8.json` |
| **Live controls & FD gradients** | `[numerical]` | All 4 records recovered from `0.12–0.20 rad` unitary + state perturbations to `3.29e-15 – 1.89e-14` (`3G → I₃` to `9.33e-16 – 4.10e-15`); cold Haar random starts hit `5.47e-14` (`Cabello 5×9`) and `5.92e-4` (`Titov 4×12`). All 6 analytic Euclidean gradients match central FD (`1.77e-10 – 1.40e-9`). `mu_cut = 1e-9` source order verified before `msum`. | `results/synth_controls_r8.json`, `results/engine_b_alt_r8.json` |
| **Engine C (Coplanarity Jacobians & sweeps)** | `[numerical]` | Sharp `~10¹⁰` SV gaps: nontrivial deformation dims `0` (`Titov 4`), `1` (`F7`), `3`/`4` (`Real 5` real/complex), `4` (`Cabello 5`). `F7(δ)` (`13` angles): `17`-POVM high-deg pool leaves `108/2,187` uncovered at all `12/12` `δ ≠ π/3` vs `0/2,187` (`IP=7`) at `δ = π/3`; `diag(0.3,0.3,0.4) ∈ W(F7(δ))` ONLY at `δ = π/3`. | `results/deform_and_skew_r8.json` |
| **Engine A (Coplanarity + `LP*(A,G)`)** | `[negative search]` | `102/102` projective (`m=5,6,7`) + `81/81` non-projective rank-1 POVM (`9` profiles, `m=4,5,6`) = **`183/183` (`100%`) `strict_valid`**, **`0` alarms**. Best strict LP: `10.0` (`f7_drop{2,3,4}_exact`, `m=6, T=7`) and `134.0` (`povm_333334`, `m=6, T=7`). | `results/engine_a_proj_r8.json`, `results/engine_a_povm_r8.json` |
| **Engine B (Joint `(A,G)↔B` + skew SAT)** | `[negative search]` | `29` batches, **`226` edge-minimal `< 45` SAT zero patterns** (`656` L-BFGS-B restarts, `22` swaps): **`210/226` (`92.9%`) `strict_valid`**, `16` `soft` (all `s₃ ≤ 1e-3`, `0` weight/overlap collapses), `206/226` inside Heron `(i)` `Tr(G²) < 1/2`, **`116` with non-unitary skew `3×3` blocks** (`0` in all 4 unitary batches), **`0` alarms**. Lowest strict `max_zero_amp = 0.251640`, `rms = 0.077931` (`warm_f7_7x6_dproj_skewG`). | `results/engine_b_alt_r8.json` |
| **Negative-control self-test** | `[exact]` | `38/38` hostile mutations rejected; `-O` and `PYTHONOPTIMIZE=1` refused; AST stdlib-only check passed; replay **`0.45 s`**. | `verify_all.sh` |

---

## 3. Exact Theorems (`[exact]`, Zero-Float Proofs in `verify_synth_r8.py`)

### 3.1 Four Record Games (`[exact]`)
All four known record games are re-verified with zero floating-point arithmetic over `ℚ(ω)` (`ω²+ω+1=0`, `ζ = e^{iπ/3} = 1+ω`) or `ℚ` (loading frozen `followup/real-analogue-game.json`):
- **Cabello `5×9 = 45`:** `5` ONBs vs `9` ONBs, `72` exact zeros, `0 / 243` uncovered classical Alice words.
- **Fourier `F7 7×7 = 49`:** `7` ONBs vs `1` four-outcome trine POVM + `6` ONBs, `83` exact zeros, `0 / 2,187` uncovered words.
- **Real analogue `5×11 = 55`:** `5` ONBs vs `9` ONBs + `2` eight-outcome POVMs over `ℚ`, `104` exact zeros, `0 / 243` uncovered words.
- **Titov `4×12 = 48`:** `4` Hesse MUBs vs `12` four-outcome Hesse POVMs, `168` exact zeros, `0 / 81` uncovered words.

### 3.2 Theorem S1: Skew-Orthogonality Dichotomy at Non-Maximal `G ≻ 0` (`[exact]`)
Prior projective CEGAR at $|\Phi_3\rangle$ (`round3`–`round6`) imposed the unitary `{0, 1, 4, 6}` zero-count rule on every `3×3` overlap matrix $M_{x,y} = U_x^\dagger V_y \in U(3)$. For a general **full-rank** two-qutrit state $G = S S^\dagger \succ 0$ ($S \in \mathrm{GL}(3, \mathbb{C})$), $M_{x,y} = U_x^\dagger S V_y^*$ obeys:

1. **Bipartite $C_4$-freeness persists for ALL full-rank $G \succ 0$:** Over the 15-variable ring $\mathbb{Z}[m_{00},\dots,m_{22},u_0,u_1,u_2,w_0,w_1,w_2]$, $(Mu)\times(Mw) = (\operatorname{cof} M)(u\times w)$ and $M^T(\operatorname{cof} M) = (\det M)I_3$. Thus linearly independent $u_1, u_2 \in \mathbb{C}^3$ map to linearly independent $S^\dagger u_1, S^\dagger u_2$, forcing at most one steered ray $v^*$ orthogonal to both.
2. **Discontinuous jump of allowed `3×3` zero counts `{0,1,4,6}` → `{0,1,2,3,4,5,6}`:** Exhaustive enumeration of all $2^9 = 512$ binary `3×3` zero masks proves:
   - Every mask with $z \ge 7$ zeros has $\operatorname{perm}(1-Z) = 0$, hence $\det(M) = 0$.
   - Across $z \in \{0,\dots,6\}$, there are exactly **`15`** non-isomorphic invertible patterns (`1, 1, 3, 4, 4, 1, 1`), of which ONLY **`4`** (`1` each for `z ∈ {0,1,4,6}`) are realizable in $U(3)$ (at `z = 4`, only the block-diagonal `1 ⊕ 2×2` shared-ray pattern is unitary).
   - At $G \ne I_3/3$, ALL `15` invertible patterns are realized by explicit rational matrices $M \in \mathrm{GL}(3, \mathbb{Q})$. Moreover, explicit exact rational witnesses $M_z$ exist for **every** $z \in \{0,1,2,3,4,5,6\}$ whose normalized Gram matrix $G = M_z M_z^T / \operatorname{Tr}(M_z M_z^T)$ simultaneously passes `G ≻ 0` (exact Sylvester minors + `Fraction` `LDL^T`), condition `(i)` $s_1 < s_2 + s_3$ (exact Heron $\operatorname{Tr}(G^2) < 1/2$), **and** Round 6 `Thm C2` $3(\operatorname{Tr} G^2)^2 + 3\operatorname{Tr}(G^4) < 1$:

| `z` | Non-iso inv (`unit`) | Explicit rational witness `M_z` (`verify_synth_r8.py`) | `det(M_z)` | `Tr(G²)` (`< 1/2`) | `Thm C2` LHS (`< 1`) | Max `m=5` words killed: unitary | Max `m=5` words killed: skew |
|---:|:---:|---|---:|---:|---:|---:|---:|
| `0` | `1` (`1`) | `[[1, 1/4, 1/4], [-1/4, 1, 1/4], [-1/4, -1/4, 1]]` | `19/16` | `163/486` (`0.335391`) | `23753/52488` (`0.452542`) | `15` | `15` |
| `1` | `1` (`1`) | `[[1, 1/4, 0], [-1/4, 1, 1/4], [1/4, -1/4, 1]]` | `73/64` | `957/2809` (`0.340691`) | `3739482/7890481` (`0.473923`) | `25` | `25` |
| `2` | `3` (`0`) | `[[1, 1/4, 0], [0, 1, 1/4], [1/4, -1/4, 1]]` | `69/64` | `119/338` (`0.352071`) | `237777/456976` (`0.520327`) | — | **`65`** |
| `3` | `4` (`0`) | `[[1, 1/4, 0], [0, 1, 1/4], [0, -1/4, 1]]` | `17/16` | `53/153` (`0.346405`) | `1294/2601` (`0.497501`) | — | **`76`** |
| `4` | `4` (`1`) | `[[1, 1/4, 1/4], [0, 1, 0], [0, 0, 1]]` *(non-unitary)* | `1` | `9/25` (`0.360000`) | `8694/15625` (`0.556416`) | `65` | **`90`** |
| `5` | `1` (`0`) | `[[1, 1/2, 0], [0, 1, 0], [0, 0, 1]]` (`M₅(1/2)`) | `1` | `5/13` (`0.384615`) | `1470/2197` (`0.669094`) | — | **`90`** |
| `6` | `1` (`1`) | `I_3` | `1` | `1/3` (`0.333333`) | `4/9` (`0.444444`) | `99` | `99` |

*(Max-word-kill columns give exact integer inclusion-exclusion maxima over all 243 words for a single projective Bob basis when $M_{0,y}$ has $z$ zeros and $M_{1..4,y}$ each have $\le 1$ zero. Note `z = 4` separates unitary block-diagonal `65` from non-unitary invertible `90`.)*

3. **Exact `T5(k)` & singular-limit check for $M_5(t) = [[1, t, 0], [0, 1, 0], [0, 0, 1]]$:** At $t = 1/2$, $G = [[5/13, 2/13, 0], [2/13, 4/13, 0], [0, 0, 4/13]]$ has leading principal minors $(5/13, 16/169, 64/2197)$, exact characteristic polynomial $(26\lambda - 8)((26\lambda)^2 - 18(26\lambda) + 64) = 0$, scaled singular values $(\tilde{s}_1, \tilde{s}_2, \tilde{s}_3) = (\sqrt{17}+1, 4, \sqrt{17}-1)$ (scale $2\sqrt{13}$), condition `(i)` gap $\tilde{s}_2 + \tilde{s}_3 - \tilde{s}_1 = 2 > 0$, $\operatorname{Tr}(G^4) = 165/2197$, and Round 7 `T5(k)` reduces to $52 + 4\sqrt{17} < 52k \iff 17 < 169(k-1)^2$, holding strictly for **all integers $k \ge 2$** (`k = 2..7` checked explicitly). Letting $t \to 0^+$ (`t = 1/10, 1/100` verified) shows exact 5-zero skew-unitary matrices exist in **every open neighborhood of $G = I_3/3$**.

### 3.3 Theorem S2: Exact Continuous Complex Phase Families over `ℚ(ω)[z, z⁻¹]` (`[exact]`)
Working symbolically in the Laurent polynomial ring $\mathbb{Q}(\omega)[z, z^{-1}]$ with unit-circle involution $z^* = z^{-1}$ ($z = e^{i\delta} \in U(1)$):
- **Fourier family $F_7(z) = \{I_3,\; \operatorname{diag}(1,1,\omega^j)F,\; \operatorname{diag}(1,1,z\omega^j)F\}_{j=0}^2$:** All 7 bases satisfy $A_x^\dagger A_x = I_3$ identically; all 21 rays are pairwise distinct iff $z^3 \ne 1$ (since $|\langle u_{1+j,a}, u_{4+k,a}\rangle|^2 = 5 + 2(z\omega^{k-j} + z^{-1}\omega^{j-k}) = 9 \iff z\omega^{k-j} = 1$, while for $a \ne b$ the norm-squared is $2 + uz + u^*z^{-1} \le 4 < 9$). All `3` degree-7 lines $(1,-\omega^k,0)$ and all `12` degree-4 lines $(0,1,-\omega^j), (0,1,-z\omega^j), (1,0,-\omega^j), (1,0,-z\omega^j)$ vanish identically in $z$. The `5` four-outcome trine Bob POVMs (`e₂ + deg-7 trine`, two `e₀ + deg-4 trines`, two `e₁ + deg-4 trines`) satisfy exact completeness $I_3$ identically and cover **`1,647 / 2,187`** words (per-setting counts `[1080, 324, 324, 324, 324]`, **`540` uncovered**) for **all $z \in U(1), z^3 \ne 1$**.
- **Cabello–Titov curve $\mathrm{Cab}(z) = \{I_3, F, \operatorname{diag}(1,1,z)F, \operatorname{diag}(1,z,1)F, \operatorname{diag}(1,z,z)F\}$:** All 5 bases are identically complete and preserve `15` exact degree-3 special lines for all $z \in U(1)$. At $z = -1$ it recovers **Cabello `5×9`** (`15` distinct rays, `+3` extra lines → `18` degree-3 lines); at $z = \omega$ it collapses to **Titov's `4` Hesse MUBs** (`12` distinct rays, `9` degree-4 lines).

---

## 4. Live Recovery Controls, FD Gradients & `mu_cut` Audit (`[numerical]`)

From `results/synth_controls_r8.json` (`14.06 s`):
- **Farley dual-truncation safeguard (`mu_cut = 1e-9`):** Source-order check confirms `mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)` strictly precedes `msum = float(mu.sum())` in `round5/lib8to11/e57_exact_core.py:run_cg_rigorous`. Synthetic regression (`[4.0] + 200,000 × 5e-10`): naive sum `4.000100000000001` vs rigorous `4.0`.
- **Analytic vs central finite-difference gradients (`eps = 1e-6`, `40` random coords each):**
  - `zero_pattern_cabello_5x9_joint_G`: `rel_err = 1.843e-10` (`max_abs = 8.388e-11`)
  - `zero_pattern_titov_4x12_povm_joint_G`: `rel_err = 1.939e-10` (`max_abs = 2.703e-10`)
  - `zero_pattern_heron_and_ov_barrier`: `rel_err = 1.395e-09` (`max_abs = 1.515e-09`)
  - `coplanarity_proj_5x3`: `rel_err = 2.699e-10` (`max_abs = 4.620e-09`)
  - `coplanarity_povm_3334_with_ov`: `rel_err = 5.354e-10` (`max_abs = 1.276e-08`)
  - `coplanarity_povm_44_ov_only`: `rel_err = 1.773e-10` (`max_abs = 3.201e-09`)
- **Perturbed-initialization live recovery (all `12/12` runs recovered `0` uncovered words!):**

| Record game | `nZ` | `LP*(A, I₃/3)` (`lb`, complete) | Perturb `rad` | Fixed `I₃/3` `max_z` (`nit`) | Joint `(A,B,G)` `max_z` (`‖3G−I₃‖_F`) | Wide `0.20 rad` joint `max_z` (`‖3G−I₃‖_F`) |
|---|---:|---|---:|---:|---:|---:|
| `cabello_5x9` (`0/243`) | `72` | `9.0` (`9.0`, `True`) | `0.15` | `7.40e-15` (`195`) | `3.29e-15` (`1.69e-15`) | `7.85e-15` (`9.33e-16`) |
| `fourier_7x7` (`0/2,187`) | `83` | `7.0` (`3.5`, `False`*) | `0.12` | `5.77e-15` (`261`) | `4.24e-15` (`1.58e-15`) | `5.67e-15` (`2.53e-15`) |
| `real_5x11` (`0/243`) | `104` | `10.5` (`10.5`, `True`) | `0.12` | `1.89e-14` (`697`) | `1.78e-14` (`3.19e-15`) | `8.86e-15` (`1.38e-15`) |
| `titov_4x12` (`0/81`) | `168` | `12.0` (`12.0`, `True`) | `0.15` | `8.16e-15` (`229`) | `5.95e-15` (`3.63e-15`) | `4.74e-15` (`4.10e-15`) |

*(\*`fourier_7x7` hit the 15 s CG pricing cap on 2,187 words; exact minimum `7` was proved in Round 7. Every joint optimization from `0.12–0.20 rad` non-maximal `G` perturbations automatically snapped back to `3G = I₃` to `9.3e-16 – 4.1e-15` `[numerical]`.)*
- **Cold Haar random starts (`results/engine_b_alt_r8.json`, with Heron condition-`(i)` barrier `Tr(G²) ≤ 0.45`):**
  - `cabello_5x9` (`72` zeros, `4` restarts): **`max_z = 5.473e-14`, `rms = 2.361e-14`**, `strict_valid = True`, Schmidt `[0.57735, 0.57735, 0.57735]`.
  - `titov_4x12` (`168` zeros, `12` four-outcome POVMs, `3` restarts): **`max_z = 5.922e-04`, `rms = 2.240e-04`**, `strict_valid = True`, Schmidt `[0.577416, 0.577347, 0.577288]` (improving from `max_z = 1.000` before adding the Heron rank-3 barrier!).

---

## 5. Engine C: Local Coplanarity Jacobians & Skew Relaxations (`[numerical]`)

From `results/deform_and_skew_r8.json` (`174.88 s`):

### 5.1 Coplanarity-Variety Jacobian Ranks (Flag Manifold `U(3)/U(1)³` or `SO(3)`)
| Configuration | Coplanar triples | `flag_dim` | `rank` | `null_dim` | `gauge_dim` | **Nontrivial def. dim** | SV gap (`σ_r / σ_{r+1}`) |
|---|---:|---:|---:|---:|---:|---:|---|
| `titov_4mub_complex` | `36` | `24` | `16` | `8` | `8` | **`0`** *(rigid)* | `2.12e+00 / 1.49e-10` |
| `fourier_7_complex` | `153` | `42` | `33` | `9` | `8` | **`1`** *(`F7(δ)`)* | `2.09e+00 / 2.04e-10` |
| `real_5x11_real` | `18` | `15` | `9` | `6` | `3` | **`3`** | `1.76e+00 / 8.03e-11` |
| `real_5x11_complex` | `18` | `30` | `18` | `12` | `8` | **`4`** | `8.16e-01 / 7.19e-11` |
| `cabello_5_complex` | `18` | `30` | `18` | `12` | `8` | **`4`** | `8.16e-01 / 1.19e-10` |

### 5.2 Phase Family Sweeps
- **`F7(δ)` (`13` angles in `(0, 2π/3)`, incl. irrational `0.37123456`, `0.89234567`, and exact `π/3`):** Every angle has `90` special lines (`{2: 75, 4: 12, 7: 3}`), `5`-trine uncovered `= 540 / 2,187` (`max_z < 1e-12`, `comp_err < 1e-12`), and `I₃/3 ∈ W(F7(δ))`. At all `12/12` angles `δ ≠ π/3`, the `17`-POVM high-degree pool (`p₀` + `16` three-ray `e₀/e₁` trines, `0` orthogonal 2-ray pairs) leaves **`108 / 2,187` uncovered** and **`diag(0.3, 0.3, 0.4) ∉ W(F7(δ))`**; only at the antipodal point `δ = π/3` do 6 orthogonal pairs appear (`11`-POVM pool: `6` 2-ray + `4` 3-ray + `p₀`, `0` uncovered, `LP = 7.0`) and `diag(0.3, 0.3, 0.4) ∈ W(F7)`.
- **`Cab(α)` (`7` angles):** `α/π = 1.0` gives Cabello (`15` rays, `69` lines, `{2:51, 3:18}`, `LP = 9.0`); `α/π = 2/3` collapses to Titov's 4 MUBs (`12` rays, `21` lines, `{2:12, 4:9}`, `inW = True`, restricted `LP = 49.0` under 4 s cap, `lb = 10.166667`, exact `12.0` in control); `α/π = 1/3` retains `69` lines (`{2:51, 3:18}`) yet `I₃/3 ∉ W`; `α/π = 1/2, 4/5` give `inW = True` (`LP = 192.0, 243.0` under 4 s cap); `α/π = 1/6, 0.222817` give `inW = False`.
- **`f5_2param_phase_family` (`19` points):** `19/19` in `W(I₃/3)`, minimum `LP = 17.666667` (`≫ 8`).
- **`real5_complex_phase_family` (`6` angles):** `α = 0` recovers `LP = 10.5`; all `5` nonzero twists (`0.15..π/2`) exit `W(I₃/3)`.

### 5.3 Skew-Orthogonality Relaxation Tests
- **2-basis 5-zero pattern (`nz_floor = 0.25` on the 4 nonzero entries preventing collapse to 6-zero `I₃`):** Fixed `I₃/3` is strictly blocked (`min_strict_loss = 0.019737`, `min_max_violation = 0.239474`), whereas `M₅(1/2)` achieves `max_zero_amp = 0.0` (`min_nonzero_amp = 0.106339`, Schmidt `[0.71044692, 0.5547002, 0.43309683]`, `Tr(G²) = 0.38461538`, `Thm C2 = 0.66909422`).
- **Round 3 uncertified/certified cores (`track2_5x8.json` `#0..2`, `track2_6x7.json` `#0..3`, `7` cores):** Removing the `7–14` intra-side non-triangle edges leaves `3–22` bipartite cross-edges that are *already* numerically satisfiable both at fixed `I₃/3` (`max_z = 5.07e-6 – 2.96e-5`) and at unconstrained `S` (`3.85e-6 – 2.09e-5`, where unconstrained `S` collapsed `s₃ → 0` on `6/7` cores). Thus Round 3's core obstructions reside in the coupled intra-side + cross-side orthogonality structure, not the bipartite cross-edges alone. (Likewise, the unconstrained 4-basis 10-ray bipartite split without distinctness on `B0, B1` hit `~10⁻¹²`.)

---

## 6. Engine A: Differentiable Coplanarity Annealing + `LP*(A, G)` (`[negative search]`)

### 6.1 Projective Alice (`results/engine_a_proj_r8.json` — `102` runs, `102/102` `strict_valid`, `0` alarms, `24.16 s`)
| Family | `n` | Target `T` | `in_W(I₃/3)` | Best strict `LP` | Max line deg | Alarms |
|---|---:|---:|---:|---:|---:|---:|
| `deform_cabello5_m5` | `8` | `8` | `2` | `243.0` | `2` | `0` |
| `nullspace_cab5_m5` | `6` | `8` | `0` | `None` | `2` | `0` |
| `deform_real5_m5` | `4` | `8` | `0` | `None` | `2` | `0` |
| `nullspace_real5_m5` | `8` | `8` | `0` | `None` | `4` | `0` |
| `deform_peres33_m5` | `5` | `8` | `0` | `None` | `6` | `0` |
| `haar_m5` | `16` | `8` | `0` | `None` | `4` | `0` |
| `deform_peres33_m6` | `5` | `7` | `0` | `None` | `6` | `0` |
| `deform_s2ext_m6` | `5` | `7` | `0` | `None` | `5` | `0` |
| `f7_drop1_m6` | `14` | `7` | `6` | **`10.0`** | `6` | `0` |
| `f7_delta_drop1_m6` | `4` | `7` | `0` | `None` | `6` | `0` |
| `haar_m6` | `14` | `7` | `0` | `None` | `2` | `0` |
| `deform_f7_m7` | `5` | `6` | `0` | `None` | `2` | `0` |
| `haar_m7` | `8` | `6` | `0` | `None` | `2` | `0` |

*Seed library indices: `peres33_m5 = [3,5,11,14,15]`, `peres33_m6 = [2,6,8,9,10,12]`, `sqrt2_real_ext_m6 = [5,14,16,20,25,28]`. In `f7_drop1_m6`, dropping basis `0` exits `W(I₃/3)`, while `drop{1..6}` exact give `LP = 10.66667, 10.0, 10.0, 10.0, 66.0, 10.66667` (`f7_drop2_exact` converged with exact `lb = 10.0`).*

### 6.2 Non-Projective Rank-1 Alice POVMs (`results/engine_a_povm_r8.json` — `81` runs, `81/81` `strict_valid`, `0` soft, `0` alarms, `8.29 s`)
An initial unscaled run showed that optimizing `det(r_i, r_j, r_k)` drives `w_min → 0` (`64/81`) to manufacture trivial zero determinants. Scaling `lam_wmin`, `lam_ov`, and `lam_comp` with `N²` eliminated all collapses completely (**`81/81 = 100% strict_valid`**, global `min w_min = 0.277778 ≥ 0.05`, `max ov_max = 0.797599 ≤ 0.90`, `comp_err ≤ 1e-12`):

| Profile | `n` (`strict`/`soft`) | Target `T` | `in_W(I₃/3)` | Best strict `LP` | `min w_min` | `max ov_max` | Alarms |
|---|---:|---:|---:|---:|---:|---:|---:|
| `povm_3334` | `9` (`9`/`0`) | `11` | `0` | `None` | `0.338770` | `0.749997` | `0` |
| `povm_3344` | `9` (`9`/`0`) | `11` | `0` | `None` | `0.348199` | `0.750267` | `0` |
| `povm_4444` | `9` (`9`/`0`) | `11` | `0` | `None` | `0.345518` | `0.751020` | `0` |
| `povm_3335` | `9` (`9`/`0`) | `11` | `0` | `None` | `0.277778` | `0.797599` | `0` |
| `povm_33334` | `9` (`9`/`0`) | `8` | `0` | `None` | `0.349981` | `0.749997` | `0` |
| `povm_33344` | `9` (`9`/`0`) | `8` | `0` | `None` | `0.348366` | `0.750286` | `0` |
| `povm_44444` | `9` (`9`/`0`) | `8` | `0` | `None` | `0.344679` | `0.751430` | `0` |
| `povm_333334` | `9` (`9`/`0`) | `7` | `1` | **`134.0`** | `0.349979` | `0.749996` | `0` |
| `povm_333344` | `9` (`9`/`0`) | `7` | `0` | `None` | `0.348291` | `0.750283` | `0` |

---

## 7. Engine B: Joint `(A, G) ↔ B` & Skew-Orthogonal SAT Synthesis (`[negative search]`)

From `results/engine_b_alt_r8.json` (`78.11 s`): `29` profile batches (`23` fresh CaDiCaL195 SAT-generated + `6` warm-started drop-Bob repaired from exact records), **`226` edge-minimal classical-no-win `< 45` zero patterns**, **`656` L-BFGS-B restarts**, `22` accepted single-edge swap repairs, **enforcing the exact condition-`(i)` Heron rank-3 barrier `Tr(G²) ≤ 0.45`** on all `vary_state = True` runs and exact intra-POVM overlap repulsion on non-projective Bob settings.

- **Strict vs soft accounting:** **`210 / 226` (`92.9%`) `strict_valid`**, `16 / 226` (`7.1%`) `soft` (all `16` failed *solely* `s₃ ≤ 1e-3`; **`0` weight collapses `w_min < 0.05` and `0` overlap collapses `ov_max > 0.90`** across all `226` patterns; minimum `max_zero_amp` among the `16` soft runs is `0.362392`). `206 / 226` (`91.2%`) strictly satisfy Heron condition `(i)` `Tr(G²) < 1/2`.
- **Unitary vs skew coverage:** All `4` unitary batches (`29/29` patterns) have **`0` non-unitary `3×3` blocks** (exact unitary `{0,1,4,6}` closure preserved by atomic minimization). Across the skew batches, **`116` patterns contain non-unitary `3×3` skew blocks**; across all-projective batches (`4,782` total `3×3` blocks), the zero-count histogram is `0: 1205, 1: 1359, 2: 687, 3: 198, 4: 1072, 5: 18, 6: 243` (`903` blocks with `z ∈ {2,3,5}`!).
- **Alarms:** **`0` alarms** (`max_zero_amp < 1e-4` threshold). Lowest strict residuals:
  - Lowest strict `max_zero_amp`: **`0.251640`** (`warm_f7_7x6_dproj_skewG` pat `#1`, `rms = 0.078167`, `77` zeros, Schmidt `[0.604519, 0.583077, 0.54275]`).
  - Lowest strict `rms_zero_amp`: **`0.077931`** (`warm_f7_7x6_dproj_skewG` pat `#2`, `max_z = 0.267126`, `77` zeros, Schmidt `[0.607295, 0.584818, 0.537755]`).

| Batch tag | Shape | State / `3×3` mode | Warm | `pats` (`strict`) | `nonU` | `best_max` | `best_rms` | `alarms` |
|---|---|---|:---:|---:|---:|---:|---:|---:|
| `5x8_proj_I3_unitary` | `5×8=40` `[3]⁸` | `I₃/3`, unitary | no | `10` (`10`) | `0` | `0.597889` | `0.132378` | `0` |
| `5x8_proj_varG_skew_a` | `5×8=40` `[3]⁸` | var `G`, skew | no | `14` (`13`) | `14` | `0.337367` | `0.146729` | `0` |
| `5x8_proj_varG_skew_b` | `5×8=40` `[3]⁸` | var `G`, skew | no | `14` (`13`) | `14` | `0.306328` | `0.137337` | `0` |
| `5x8_proj_varG_skew_c` | `5×8=40` `[3]⁸` | var `G`, skew | no | `12` (`10`) | `12` | `0.268279` | `0.147422` | `0` |
| `5x8_4out_I3` | `5×8=40` `[4]⁸` | `I₃/3` | no | `6` (`6`) | `0` | `0.581752` | `0.199143` | `0` |
| `5x8_4out_varG` | `5×8=40` `[4]⁸` | var `G` | no | `8` (`8`) | `0` | `0.310345` | `0.139791` | `0` |
| `5x8_mix34_varG` | `5×8=40` `[3⁴,4⁴]` | var `G`, skew | no | `8` (`8`) | `8` | `0.327961` | `0.149657` | `0` |
| `5x8_6out_varG` | `5×8=40` `[6]⁸` | var `G` | no | `5` (`3`) | `0` | `0.474055` | `0.133319` | `0` |
| `5x8_8out_varG` | `5×8=40` `[8]⁸` | var `G` | no | `4` (`1`) | `0` | `0.409691` | `0.139796` | `0` |
| `6x7_proj_I3_unitary` | `6×7=42` `[3]⁷` | `I₃/3`, unitary | no | `8` (`8`) | `0` | `0.895213` | `0.124618` | `0` |
| `6x7_proj_varG_skew_a` | `6×7=42` `[3]⁷` | var `G`, skew | no | `12` (`11`) | `12` | `0.297453` | `0.123129` | `0` |
| `6x7_proj_varG_skew_b` | `6×7=42` `[3]⁷` | var `G`, skew | no | `12` (`12`) | `12` | `0.301489` | `0.137840` | `0` |
| `6x7_4out_I3` | `6×7=42` `[4]⁷` | `I₃/3` | no | `6` (`6`) | `0` | `0.503438` | `0.200872` | `0` |
| `6x7_4out_varG` | `6×7=42` `[4]⁷` | var `G` | no | `8` (`8`) | `0` | `0.268478` | `0.138513` | `0` |
| `6x7_6out_varG` | `6×7=42` `[6]⁷` | var `G` | no | `4` (`4`) | `0` | `0.410468` | `0.150490` | `0` |
| `7x6_proj_I3_unitary` | `7×6=42` `[3]⁶` | `I₃/3`, unitary | no | `5` (`5`) | `0` | `0.646699` | `0.130224` | `0` |
| `7x6_proj_varG_skew` | `7×6=42` `[3]⁶` | var `G`, skew | no | `8` (`7`) | `8` | `0.381029` | `0.149636` | `0` |
| `7x6_trine_mix_varG` | `7×6=42` `[4,3⁵]` | var `G`, skew | no | `8` (`8`) | `8` | `0.264525` | `0.129675` | `0` |
| `7x6_4out_varG` | `7×6=42` `[4]⁶` | var `G` | no | `6` (`6`) | `0` | `0.377728` | `0.161338` | `0` |
| `4x11_4out_I3` | `4×11=44` `[4]¹¹` | `I₃/3` | no | `6` (`6`) | `0` | `0.410426` | `0.194450` | `0` |
| `4x11_4out_varG` | `4×11=44` `[4]¹¹` | var `G` | no | `8` (`8`) | `0` | `0.296665` | `0.133679` | `0` |
| `4x11_5out_varG` | `4×11=44` `[5]¹¹` | var `G` | no | `6` (`4`) | `0` | `0.311489` | `0.147831` | `0` |
| `4x10_4out_varG` | `4×10=40` `[4]¹⁰` | var `G` | no | `6` (`6`) | `0` | `0.375548` | `0.161976` | `0` |
| `warm_cab5x8_unitary` | `5×8=40` `[3]⁸` | `I₃/3`, unitary | yes | `6` (`6`) | `0` | `0.933473` | `0.342927` | `0` |
| `warm_cab5x8_skewG` | `5×8=40` `[3]⁸` | var `G`, skew | yes | `10` (`9`) | `10` | `0.275928` | `0.103724` | `0` |
| `warm_f7_7x6_dproj_skewG` | `7×6=42` `[4,3⁵]` | var `G`, skew | yes | `6` (`6`) | `6` | **`0.251640`** | **`0.077931`** | `0` |
| `warm_f7_7x6_dtrine_skewG` | `7×6=42` `[3]⁶` | var `G`, skew | yes | `6` (`6`) | `6` | `0.428902` | `0.131412` | `0` |
| `warm_tit4x11_varG` | `4×11=44` `[4]¹¹` | var `G` | yes | `8` (`7`) | `0` | `0.507613` | `0.079305` | `0` |
| `warm_real5x8_varG` | `5×8=40` `[8²,3⁶]` | var `G`, skew | yes | `6` (`5`) | `6` | `0.362392` | `0.118804` | `0` |

---

## 8. Scope Limits & Honest Caveats

1. **Non-exhaustiveness:** Engines A and B are heuristic continuous / SAT-sampled searches (`[negative search]`); finding `0` games proves no global impossibility of `< 45` (which remains **OPEN**).
2. **Active-set non-maximal probe cap in Engine A:** `sample_valid_G_in_W` capped its Clarabel active set at `85` minimal raysets and returned `0` verified `||3G - I₃||_F > 1e-3` marginals on Engine A's `183` configurations; non-maximal state feasibility was directly probed in Engine C (`diag(0.3, 0.3, 0.4) ∈ W(F7)` vs `∉ W(F7(δ))` for all `12/12` `δ ≠ π/3`) and optimized jointly across all `22` variable-`G` batches of Engine B (`7` fixed-`I₃/3` + `22` variable-`G` = `29`).
3. **CG time caps:** Short per-run CG time limits (`3–4.5 s` in Engine A, `2.5–4 s` in Engine C) mean upper bounds `lp_val` on un-converged general configurations (e.g., `F7(δ ≠ π/3)` showing `2187.0` with projective-only seeding) are valid *restricted* LP upper bounds, not exact global `LP*`; true low-`LP` structure on `F7(δ)` was independently measured via the exact `17`-POVM high-degree pool (`108/2,187` uncovered).
4. **Prior `5×8` skew CEGAR:** Theorem S1 explains *why* a non-maximal projective `5×8` CEGAR cannot reuse the unitary `{0,1,4,6}` block rule; closing non-maximal skew `5×8` exhaustively remains an open future target.

---

## 9. File Inventory & Regeneration Commands

- **Trusted verifier (stock Python 3.9.6, stdlib-only, zero repo/third-party imports):**
  - `verify_synth_r8.py` — re-verifies all 4 record games, Theorems S1 & S2, `mu_cut` source order, all 5 JSON receipts, and `38` hostile negative controls (`--selftest`).
  - `verify_all.sh` — checks `SHA256SUMS`, confirms `-O` and `PYTHONOPTIMIZE=1` exit nonzero, and runs `python3 -B verify_synth_r8.py --selftest`.
- **Untrusted offline synthesis scripts (never imported by verifier; require scientific Python venv with `numpy, scipy, clarabel, pysat`):**
  - `common_r8.py`
  - `run_controls_and_def_r8.py` → `results/synth_controls_r8.json`, `results/deform_and_skew_r8.json`
  - `run_engine_a_r8.py --procs 2` → `results/engine_a_proj_r8.json`, `results/engine_a_povm_r8.json`
  - `run_engine_b_r8.py --procs 3` → `results/engine_b_alt_r8.json`
- **Archived JSON receipts:** `results/{synth_controls_r8,deform_and_skew_r8,engine_a_proj_r8,engine_a_povm_r8,engine_b_alt_r8}.json`
- **Checksums:** `SHA256SUMS` (all files in `round8/synth_cont/` except `SHA256SUMS` itself).
