# PC-1816 Round 8 Wave 2 (`peres_deform`): `Peres-33 7×7` Deformation, Exact `P7(z)` Family, New Complex `P7(i) 7×7`, & Polyhedral POVM Compression

**Track:** `round8/peres_deform/` (Wave 2 — exploiting `Peres-33 7×7 = 49` tetrahedron compression principle)  
**Owner:** `proj13`  
**Status:** Complete — **no `< 45` overall game and no `< 49` all-real game found (`0` alarms across `13,328` polyhedral sweep tuples + `202` targeted continuous/alternating runs)**; discovered **exact symbolic 1-parameter complex phase family `P7(z)` (`Thm P2`)** and **new-in-repo genuinely-complex exact `7×7 = 49` game `P7(i)` over `ℚ(i√2)`** (plus complex KS set `Peres-33(i)`). Global PC-1816 minimum remains **OPEN** (`Cabello 5×9 = 45` `[literature]`; repo all-real best remains `Peres-33 7×7 = 49`).  
**Verification command (sandboxed, stock Python 3.9.6, stdlib-only):**
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/peres_deform
bash verify_all.sh
```

---

## 1. Convention, Pinning & Claim-Label Policy

- **Read-only pinned source certificate:** `round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json`, SHA-256 `22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb`.
- **Steered-effect notation (unambiguous transpose):** For a normalized pure two-qutrit state $|\Psi\rangle = \sqrt{3}(S \otimes I_3)|\Phi_3\rangle = \sum_{j,k} S_{jk}|j\rangle_A|k\rangle_B$ ($\operatorname{Tr}(S S^\dagger) = 1$, Alice marginal $G = S S^\dagger$, reducing to $S = I_3/\sqrt{3}, G = I_3/3$ at $|\Phi_3\rangle$), Alice rank-1 effects $E_{x,a} = w_{x,a}|u_{x,a}\rangle\langle u_{x,a}|$, and Bob rank-1 effects $F_{y,b} = \tilde{w}_{y,b}|v_{y,b}\rangle\langle v_{y,b}|$, we store steered Bob rays $r_{y,b} = v_{y,b}^*$ so physical effects satisfy $F_{y,b}^T = \tilde{w}_{y,b}|r_{y,b}\rangle\langle r_{y,b}|$ and
  $$P(a,b \mid x,y) = \operatorname{Tr}\!\big((E_{x,a} \otimes F_{y,b})|\Psi\rangle\langle\Psi|\big) = \operatorname{Tr}\!\big(E_{x,a}\, S F_{y,b}^T S^\dagger\big) = w_{x,a}\tilde{w}_{y,b}\, \big|u_{x,a}^\dagger S\, r_{y,b}\big|^2.$$
- **Strict zero-slack thresholds** (explicitly pinned in `results/peres_synth_r8.json:strict_thresholds`): `w_min >= 0.05`, `ov_max <= 0.90`, `comp_err <= 1e-12`, and `s3_min > 1e-3`.
- **Claim labels:** `[exact]` (zero-float arithmetic over `ℚ`, `ℚ(√2)`, `ℚ(i√2)`, `ℚ(√3)`, `ℚ(√5)`, `ℚ(√-3)`, or `ℚ(√2)[z, z⁻¹]` in `verify_peres_deform_r8.py`), `[numerical]`, `[negative search]`, `[literature]`.

---

## 2. Executive Summary

| Result | Label | Summary | Artifact / Verifier |
|---|---|---|---|
| **Pinned `Peres-33 7×7 = 49` (real)** | `[exact]` | Re-verified over `ℚ(√2)`: `0/2,187` fwd, `0/2,916` rev, `72` exact zeros, Bob `drop1 = [36]*6 + [48]`, `9` distinct squared overlaps. | `verify_peres_deform_r8.py` `[2/6]` |
| **NEW-IN-REPO `P7(i) 7×7 = 49` (complex `ℚ(i√2)`)** | `[exact]` | `7` ONBs vs `6` ONBs + `1` all-real regular tetrahedron POVM in `ℤ[i√2]` (`certs/p7_imag_7x7_game_r8.json`, SHA-256 `db7042cf...`): `0/2,187` fwd, `0/2,916` rev, `72` zeros, `drop1 = [36]*6 + [48]`. **Unitary & anti-unitary inequivalent to real `Peres-33 7×7`:** exact Bargmann invariant `B = 23/64 + (5/32)i√2` (`|Im B|² = 25/512 > 0`) and only **`7` rational squared overlaps** `{0, 1/16, 1/4, 3/8, 1/2, 9/16, 1}` (vs `9` irrational for `P7(0)`). Its 33-ray completion **`Peres-33(i)`** (`72` edges, `16` ONBs) is proved **KS-uncolorable** by built-in exact backtracking. | `certs/p7_imag_7x7_game_r8.json`, `verify_peres_deform_r8.py` `[2/6]` |
| **Theorem P1 (`ℚ(√2)` exact coplanarity Jacobians)** | `[exact]` | Zero-float Gaussian elimination over `ℚ(√2)` (`J_ℂ = J_ℝ ⊕ J_im`): **`p7` is infinitesimally coplanarity-rigid in `ℝ³`** (`rk = 18`, `null = 3 = dim SO(3)`, `nontriv = 0`), and has **EXACTLY `1` nontrivial complex deformation in `ℂ³`** (`rk = 18 + 15 = 33`, `null = 9 = 8 + 1`, `v_{P7} ∈ ker J_im` strictly outside `su(3)/so(3)`). Also `b6`: `rk 9` (`nontriv 6`) real / `18` (`10`) complex; `b6 + tet`: `rk 15` (`nontriv 6`) real / `27` (`12`) complex. | `verify_peres_deform_r8.py` `[3/6]`, `results/p7_deform_and_jac_r8.json` |
| **Theorem P2 (Exact `P7(z)` phase circle)** | `[exact]` | Over `ℚ(√2)[z, z⁻¹]` (`|z| = 1`), replacing `√2 → z√2` in `p7` preserves all `7` ONBs, all `210` pairwise-distinct ray pairs, all `30` orthogonal pairs, and all `76` coplanar triples (`85` lines) for **EVERY `z ∈ U(1)`**. Exact splitting `v_+† w_± = √2(1 ± z⁻²) = 0 ⇔ z⁴ = 1` selects **only** `z = ±1` (`Peres-33`) and `z = ±i` (`P7(i)`). `4` universal POVMs (`3` five-out + `1` tet) are complete identically and cover **`1,611/2,187` (`576` uncov)** with `0` accidental zeros for **every** `z ∈ U(1)`. | `verify_peres_deform_r8.py` `[4/6]`, `results/p7_deform_and_jac_r8.json` |
| **18 core polyhedral tight-frame POVMs** | `[exact]` | Exact zero-float completeness over `ℚ`, `ℚ(√2)`, `ℚ(i√2)`, `ℚ(√3)`, `ℚ(√5)`, `ℚ(√-3)` (tetrahedron, all `5` inscribed dodecahedral tetrahedra, icosahedron, cuboctahedron, dodecahedron, real `60°` trine+`e₀`, 4 five-out skew-crosses, 2 eight-out `Real 5×11`, Eisenstein trine+`e₂`, Hesse SIC-9). | `verify_peres_deform_r8.py` `[5/6]` |
| **Polyhedral compression sweep** | `[negative search]` | `15` KS/algebraic libraries × `62` symmetric tight frames + auto-discovered 4-outcome POVMs (`13,328` Alice tuples, `m = 4..8`, `16.1 s`): live-recovers **all 6 exact records** (`Cabello 5×9=45`, `Titov 4×12=48`, `F7 7×7=49`, `Peres-33 7×7=49`, `P7(i) 7×7=49`, `Real 5×11=55`); **`0` games `< 45`, `0` all-real `< 49`**. | `results/polyhedral_sweep_r8.json` |
| **Targeted continuous & alternating synthesis** | `[negative search]` | Live recovery controls: `6/6` on `Peres-33 7×7` & `P7(i) 7×7` (`3.62e-15 – 1.00e-14`, joint runs self-test `3G → I₃` to `1.14e-15 – 4.86e-15`). FD cross-repulsion `rel_err = 1.028e-9`. Engine A: **`62/62` strict, `0` collapsed (`min_rays = 14`), `0` alarms**. Engine B: `20` batches / `140` SAT patterns (`420` restarts, `56` swaps), **`110/140` strict, `30` soft, `121` w/ non-unitary skew `3×3` blocks, `0` non-U in unitary batches, `0` alarms**. Lowest strict residual: `max_z = 0.122986` (`p33_7x6_donb_C_varG`, `p7i_7x6_donb_C_varG`). | `results/peres_synth_r8.json` |
| **Self-test & replay** | `[exact]` | `32/32` hostile negative controls rejected; `-O` & `PYTHONOPTIMIZE=1` refused; AST stdlib-only check passed; `verify_peres_deform_r8.py` **`2.30 s`**. | `verify_all.sh` |

---

## 3. Exact Theorems (`[exact]`) & Sweeps (`[numerical]`)

### 3.1 New-in-Repo Complex `P7(i) 7×7 = 49` Game & `Peres-33(i)` KS Set (`[exact]`)
Stored in `certs/p7_imag_7x7_game_r8.json` (SHA-256 `db7042cf4653b2d6b89592450683055c8fa2388c90d569eb421ca6f8379cc55f`), with **every vector entry purely in `ℤ[i√2]`**:
- **Alice (`7` ONBs, `21` rays):** obtained from `Peres-33 p7` by substituting $\sqrt{2} \mapsto i\sqrt{2}$: $I_3$, $\{(1,1,0),(1,-1,\pm i\sqrt{2})\}$, $\{(1,-1,0),(1,1,\pm i\sqrt{2})\}$, and cyclic permutations.
- **Bob (`6` ONBs + `1` all-real regular tetrahedron, `22` outcomes, steered rays $r_{y,b} = v_{y,b}^*$):**
  - $\{e_0, (0, \mp i\sqrt{2}, 1), (0, 1, \mp i\sqrt{2})\}$ and cyclic $e_1, e_2$ pairs (unit weights `1`),
  - $\{(1,1,1), (1,1,-1), (1,-1,1), (1,-1,-1)\}$ (unit weights `3/4`).
- **Coverage:** `0 / 2,187` forward uncovered, `0 / 2,916` reverse uncovered, `72` exact zeros, Bob `drop1 = [36, 36, 36, 36, 36, 36, 48]`.
- **Inequivalence proof:**
  1. Over all 27 triples across `Alice[1], Alice[3], Alice[5]`, the maximum squared imaginary Bargmann invariant is $|\operatorname{Im} B|^2 = 25/512 > 0$ (attained at $B = \frac{23}{64} + \frac{5}{32}i\sqrt{2}$, $|\operatorname{Im} B| \approx 0.220971$). Since $|\operatorname{Im} B|$ is strictly invariant under all unitary, anti-unitary, and per-ray phase maps, and vanishes identically on every real configuration, `P7(i)` is unitarily and anti-unitarily inequivalent to real `Peres-33 7×7`.
  2. `P7(i)` has only **`7` distinct rational squared overlaps** `{0, 1/16, 1/4, 3/8, 1/2, 9/16, 1}` (vs `9` in `ℚ(√2)` for `Peres-33 p7`), and is also distinct from `F7 7×7 = 49` (`{2:36, 3:40, 4:9}` vs `{2:75, 4:12, 7:3}` special lines).
  3. The 33-ray union `Peres-33(i)` (`21` Alice + `12` non-standard Bob rays, `72` orthogonal pairs, `16` ONBs) is proved **0-1 KS-uncolorable** by exact pure-Python backtracking inside `verify_peres_deform_r8.py`.

### 3.2 Theorem P1: Exact Coplanarity Jacobians (`[exact]` over `ℚ(√2)` + `[numerical]` SVD)
Since `p7`, `b6`, and `b6 + tet` are real, their complex Stiefel/flag tangent Jacobians block-diagonalize as $J_{\mathbb{C}} = J_{\mathbb{R}} \oplus J_{\mathrm{im}}$ over `ℚ(√2)` with zero square roots via unnormalized norm-preserving generators ($d r_p = n_p r_q, d r_q = \mp n_q r_p$):

| Configuration | Field | `N` (`dist`) | Lines | Triples | `ambient_dim` | `rank` | `null` | `gauge` | **`nontriv`** | SVD gap (`σ_r / σ_{r+1}`) | Proof |
|---|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `p7_real` | `ℝ` | `21` (`21`) | `85` | `76` | `21` | **`18`** | `3` | `3` | **`0`** *(rigid)* | `1.23e+00 / 8.73e-16` | `[exact]` |
| `p7_complex` | `ℂ` | `21` (`21`) | `85` | `76` | `42` | **`33`** | `9` | `8` | **`1`** *(`P7(z)`)* | `1.23e+00 / 8.92e-16` | `[exact]` |
| `p7_imag_complex` | `ℂ` | `21` (`21`) | `85` | `76` | `42` | `33` | `9` | `8` | `1` | `1.45e+00 / 8.18e-16` | `[numerical]` |
| `b6_real` | `ℝ` | `18` (`15`) | `63` | `180` | `18` | **`9`** | `9` | `3` | **`6`** | `4.00e+00 / 1.51e-15` | `[exact]` |
| `b6_complex` | `ℂ` | `18` (`15`) | `63` | `180` | `36` | **`18`** | `18` | `8` | **`10`** | `4.00e+00 / 1.89e-15` | `[exact]` |
| `b6_plus_tet_real` | `ℝ` | `22` (`19`) | `117` | `204` | `24` | **`15`** | `9` | `3` | **`6`** | `1.12e+00 / 1.49e-15` | `[exact]` |
| `b6_plus_tet_complex` | `ℂ` | `22` (`19`) | `117` | `204` | `47` | **`27`** | `20` | `8` | **`12`** | `1.12e+00 / 1.68e-15` | `[exact]` |
| `b6i_plus_tet_complex` | `ℂ` | `22` (`19`) | `117` | `204` | `47` | `27` | `20` | `8` | `12` | `1.12e+00 / 1.73e-15` | `[numerical]` |

*For `p7_complex`, $J_{\mathrm{im}}$ has exact rank `15` (`null = 6`); the explicit `P7(z)` tangent vector $v_{P7}$ (entry `1` on pair `(1,2)` of bases `1..6`, `0` elsewhere) satisfies $J_{\mathrm{im}} v_{P7} = 0$ and $\operatorname{rank}([G_{\mathfrak{su}(3)/\mathfrak{so}(3)}; v_{P7}]) = 6$ (strictly non-gauge) `[exact]`.*

### 3.3 Theorem P2 (`[exact]`) & `P7(δ)` / `b6(θ)+tet` Sweeps (`[numerical]`)
- **`P7(z)` over `ℚ(√2)[z, z⁻¹]` (`[exact]`):** Replacing $\sqrt{2} \mapsto z\sqrt{2}$ (`|z| = 1`) keeps all `7` bases exactly orthonormal, all `210` ray pairs strictly distinct (verified via exact triangle bound on $|u^\dagger v|^2 < \|u\|^2\|v\|^2$), all `30` orthogonal pairs, and all `76` coplanar triples (`85` lines: `{2:36, 3:40, 4:9}`) identically in $z$. In $e_0^\perp$, the 4 special lines $v_\pm = (0,\sqrt{2},\pm z)$ and $w_\pm = (0,1,\pm z^{-1}\sqrt{2})$ satisfy $v_+^\dagger w_\pm = \sqrt{2}(1 \pm z^{-2})$, yielding orthogonal pairs **iff $z^4 = 1$** ($z = \pm 1 \to \text{Peres-33}$, $z = \pm i \to P_7(i)$). The `4` universal POVMs (`3` five-outcome $\{e_k, v_\pm, w_\pm\}$ with weights `(1, 1/2, 1/2, 1/2, 1/2)` + `1` regular tetrahedron with weights `3/4`) satisfy completeness $I_3$ identically and cover **`1,611 / 2,187`** words (`576` uncovered) with **zero accidental extra zeros** for every $z \in U(1)$ (proved via reverse triangle inequality on every nonzero inner product!).
- **`P7(δ)` numerical sweep (`12` angles in `[0, π]`, `results/p7_deform_and_jac_r8.json`, `51.19 s`):** All `12/12` have `85` lines, `30` orth pairs, `4p_unc = 576`, and `I₃/3 ∈ W`. The special-line ONB count jumps from `10` (`z⁴ ≠ 1`, `0` 2-ray / `0` 3-ray mixtures in $e_0^\perp$) to `16` (`z⁴ = 1`, `2` 2-ray pairs in $e_0^\perp$). Interestingly, non-maximal `diag(0.3, 0.3, 0.4) ∈ W(P7(δ))` at `δ/π ∈ {0.25, 0.5, 0.75}` (including `P7(i)`!), whereas it is `False` at real `δ/π ∈ {0, 1}`!
- **Real `b6(θ) + tet` sweep (`7` angles):** `atan(√2)` achieves **exact `LP* = 7.0, lb = 7.0`** (`19` rays, `117` lines); `π/6, 1.05, π/3` have `inW = True` (`LP = 57.0, lb = 1.540541` under 4 s cap); `π/5, π/4` (`13` rays collapse), and `1.25` have `inW = False`.

---

## 4. Polyhedral POVM Compression Sweep (`[negative search]`, `16.1 s`)

From `results/polyhedral_sweep_r8.json`: **`15` KS/algebraic libraries** × **`62` symmetric tight-frame POVMs** (standard + 45°-rotated + all `5` dodecahedron-inscribed tetrahedra, `2` icosahedra, cuboctahedron, `2` dodecahedra, `6` real `60°` trines+`e_k`, `9` real 5-out skew-crosses, `8`-out `Real 5×11` `O(3,ℤ)` orbit, `6` `H₃` 6-out axis+pentagons, `9` complex Eisenstein trines+`e_k`, Hesse SIC-9, `3` complex `i√2` skew-crosses, `12` Hesse 4-out POVMs) + per-library auto-discovered 4-outcome tight frames (`13,328` Alice tuples across `m = 4..8`). Exact zero-float completeness of `18` core algebraic representatives is verified in `verify_peres_deform_r8.py` `[5/6]`.

| Library | Field | Rays / ONBs | `+POVMs` (`auto4`) | Tuples tested | Best exact covers found (`*` uses non-proj Bob) | Alarms (`<45` / `R<49`) |
|---|:---:|---:|---:|---:|---|---:|
| `CK_31` | `R` | `31 / 17` | `71` (`34`) | `834` | *(none)* | `0 / 0` |
| `CK_31_comp` | `R` | `51 / 37` | `73` (`36`) | `919` | *(none)* | `0 / 0` |
| `E57` | `C` | `57 / 22` | `83` (`21`) | `923` | **`4×12=48*`**, **`5×9=45`**, `6×9=54`, **`7×7=49*`**, `m=8 lp=10.0` | `0 / 0` |
| `H3_icosa_clos` | `R` | `181 / 60` | `73` (`36`) | `920` | *(none)* | `0 / 0` |
| `H3_icosa_orth` | `R` | `300 / 179` | `73` (`36`) | `920` | *(none)* | `0 / 0` |
| `Peres_0_union_i` | `C` | `57 / 28` | `83` (`21`) | `918` | **`7×7=49*`** | `0 / 0` |
| `Peres_33` | `R` | `33 / 16` | `58` (`21`) | `821` | **`7×7=49*`**, `8×7=56*` | `0 / 0` |
| `Peres_33_imag` | `C` | `33 / 16` | `83` (`21`) | `819` | **`7×7=49*`**, `8×7=56*` | `0 / 0` |
| `Peres_57` | `R` | `57 / 40` | `59` (`22`) | `919` | *(none)* | `0 / 0` |
| `Schutte_mix_33` | `R` | `33 / 18` | `64` (`27`) | `857` | *(none)* | `0 / 0` |
| `YuOh_13_s1` | `R` | `25 / 16` | `64` (`27`) | `828` | *(none)* | `0 / 0` |
| `phi_real` | `R` | `109 / 24` | `73` (`36`) | `906` | *(none)* | `0 / 0` |
| `real2_49v` | `R` | `49 / 26` | `73` (`36`) | `912` | **`5×11=55*`**, `6×11=66*`, `m=7,8 lp=10.5` | `0 / 0` |
| `sqrt2_real_ext` | `R` | `109 / 38` | `68` (`31`) | `916` | **`5×11=55*`**, `6×11=66*`, `m=7,8 lp=10.5` | `0 / 0` |
| `u12_fourier` | `C` | `75 / 31` | `80` (`18`) | `916` | `m=7,8 lp=10.0` | `0 / 0` |

*All 6 known exact records (`4×12`, `5×9`, `F7 7×7`, `Peres-33 7×7`, `P7(i) 7×7`, `Real 5×11`) were live-recovered; zero `< 45` overall and zero `< 49` all-real games were found.*

---

## 5. Targeted Continuous & Alternating Synthesis (`[negative search]`, `93.23 s`)

From `results/peres_synth_r8.json` (`mu_cut = 1e-9` order verified before `msum`):

### 5.1 Live Positive Recovery Controls & FD Check (`[numerical]`)
- **Cross-POVM distinct-ray repulsion central FD check (`eps = 1e-6, 40 coords`):** `rel_err = 1.028e-09` (`max_abs = 1.417e-08`).
- **`peres33_7x7_real` (`72` zeros):** fixed `I₃/3` (`0.12 rad`) `7.16e-15` (`nit=228`); joint `G` (`0.12 rad`) `1.00e-14` (`‖3G−I₃‖_F = 4.86e-15`, `nit=239`); wide joint `G` (`0.20 rad`) `3.75e-15` (`‖3G−I₃‖_F = 1.91e-15`, `nit=256`).
- **`p7_imag_7x7_complex` (`72` zeros):** fixed `I₃/3` (`0.12 rad`) `5.67e-15` (`nit=281`); joint `G` (`0.12 rad`) `4.77e-15` (`‖3G−I₃‖_F = 1.30e-15`, `nit=244`); wide joint `G` (`0.20 rad`) `3.62e-15` (`‖3G−I₃‖_F = 1.14e-15`, `nit=283`).
- Both `Peres-33 7×7` and `P7(i) 7×7` self-tested `3G = I₃` to `~10⁻¹⁵` under joint optimization!

### 5.2 Targeted Engine A (Distinct-Ray Guarded — `62/62` `strict_valid`, `0` collapsed, `min_rays = 14`)
| Family | `n` (`strict`) | Target `T` | `min_rays` | `in_W(I₃/3)` | Best strict `LP` | Alarms |
|---|---:|---:|---:|---:|---:|---:|
| `cab4_plus_4out_m5` | `4` (`4`) | `8` | `16` | `0` | `None` | `0` |
| `cab5_plus_4out_m6` | `6` (`6`) | `7` | `15` | `2` | `9.0` | `0` |
| `deform_b5tet_m6` | `4` (`4`) | `7` | `19` | `0` | `None` | `0` |
| `deform_b6tet_m7` | `4` (`4`) | `6` | `22` | `0` | `None` | `0` |
| `deform_p7_m7` | `6` (`6`) | `6` | `21` | `0` | `None` | `0` |
| `deform_p7i_m7` | `3` (`3`) | `6` | `20` | `0` | `None` | `0` |
| `p7_drop1_m6` | `21` (`21`) | `7` | `17` | `0` | `None` | `0` |
| `p7_drop2_m5` | `8` (`8`) | `8` | `14` | `0` | `None` | `0` |
| `p7i_drop1_m6` | `6` (`6`) | `7` | `18` | `1` | `98.0` | `0` |

### 5.3 Targeted Engine B (`20` batches, `140` SAT patterns, `420` restarts, `56` swaps; `110` strict / `30` soft)
Both **strict-only** and **(all-pattern)** minima are shown side by side for every batch. Soft breakdown across the `30` soft patterns: `28` failed `s₃ ≤ 1e-3`, `1` failed `bob_w_min < 0.05`, `2` failed `bob_ov_max > 0.90` (`1` failed two criteria). Both unitary batches (`12/12` patterns) have `0` non-unitary `3×3` blocks.

| Batch tag | Shape | Field | Mode | Warm | `pats` (`str`/`soft`) | `nonU` | `max_z`: strict (all) | `rms_z`: strict (all) | Alarms (`<45`/`R<49`) |
|---|---|:---:|---|:---:|---:|---:|---:|---:|---:|
| `p33_7x6_donb_R_I3` | `7x6=42` | `R` | `I3/3, unit` | yes | `6` (`6`/`0`) | `0` | `0.995989` (`0.995989`) | `0.271966` (`0.271966`) | `0`/`0` |
| `p33_7x6_donb_R_varG` | `7x6=42` | `R` | `var G, skew` | yes | `8` (`6`/`2`) | `8` | `0.123786` (`0.123786`) | **`0.047218`** (`0.047218`) | `0`/`0` |
| `p33_7x6_donb_C_varG` | `7x6=42` | `C` | `var G, skew` | yes | `8` (`7`/`1`) | `8` | **`0.122986`** (`0.122986`) | `0.047520` (`0.047520`) | `0`/`0` |
| `p33_7x6_dtet_R_varG` | `7x6=42` | `R` | `var G, skew` | yes | `6` (`5`/`1`) | `6` | `0.445072` (`0.374158`) | `0.138133` (`0.120791`) | `0`/`0` |
| `p33_7x6_dtet_C_varG` | `7x6=42` | `C` | `var G, skew` | yes | `6` (`6`/`0`) | `6` | `0.337042` (`0.337042`) | `0.137377` (`0.137377`) | `0`/`0` |
| `p33_6x7_d0_R_varG` | `6x7=42` | `R` | `var G, skew` | yes | `8` (`5`/`3`) | `8` | `0.434032` (`0.434032`) | `0.137646` (`0.131134`) | `0`/`0` |
| `p33_6x7_d0_C_varG` | `6x7=42` | `C` | `var G, skew` | yes | `8` (`3`/`5`) | `8` | `0.524595` (`0.288329`) | `0.150812` (`0.104893`) | `0`/`0` |
| `p33_6x7_d6_R_varG` | `6x7=42` | `R` | `var G, skew` | yes | `6` (`4`/`2`) | `6` | `0.430266` (`0.338987`) | `0.130874` (`0.114771`) | `0`/`0` |
| `p33_6x7_mix46_C_varG` | `6x7=42` | `C` | `var G, skew` | no | `6` (`6`/`0`) | `6` | `0.268699` (`0.268699`) | `0.122129` (`0.122129`) | `0`/`0` |
| `p7i_7x6_donb_C_varG` | `7x6=42` | `C` | `var G, skew` | yes | `8` (`7`/`1`) | `7` | **`0.122986`** (`0.122986`) | `0.047550` (`0.047550`) | `0`/`0` |
| `p7i_6x7_d0_C_varG` | `6x7=42` | `C` | `var G, skew` | yes | `8` (`4`/`4`) | `8` | `0.354017` (`0.354017`) | `0.127931` (`0.124626`) | `0`/`0` |
| `real_6x8_p33_I3` | `6x8=48` | `R` | `I3/3, unit` | yes | `6` (`6`/`0`) | `0` | `0.999868` (`0.999868`) | `0.268740` (`0.268740`) | `0`/`0` |
| `real_6x8_p33_varG` | `6x8=48` | `R` | `var G, skew` | yes | `8` (`6`/`2`) | `8` | `0.404598` (`0.404598`) | `0.138007` (`0.138007`) | `0`/`0` |
| `real_6x8_4out_varG` | `6x8=48` | `R` | `var G, skew` | no | `6` (`4`/`2`) | `0` | `0.421688` (`0.419772`) | `0.142068` (`0.142068`) | `0`/`0` |
| `real_5x9_r511_varG` | `5x9=45` | `R` | `var G, skew` | yes | `8` (`6`/`2`) | `8` | `0.296941` (`0.296941`) | `0.069036` (`0.069036`) | `0`/`0` |
| `real_5x9_mix34_varG` | `5x9=45` | `R` | `var G, skew` | no | `6` (`5`/`1`) | `6` | `0.392500` (`0.392500`) | `0.164692` (`0.151959`) | `0`/`0` |
| `real_5x8_mix34_varG` | `5x8=40` | `R` | `var G, skew` | no | `6` (`6`/`0`) | `6` | `0.321143` (`0.321143`) | `0.128648` (`0.128648`) | `0`/`0` |
| `cab_5x8_7onb_trine` | `5x8=40` | `C` | `var G, skew` | yes | `8` (`8`/`0`) | `8` | `0.326699` (`0.326699`) | `0.137227` (`0.137227`) | `0`/`0` |
| `cab_5x8_6onb_2x4out` | `5x8=40` | `C` | `var G, skew` | yes | `8` (`7`/`1`) | `8` | `0.397756` (`0.397756`) | `0.136309` (`0.136309`) | `0`/`0` |
| `cab_5x8_7onb_cub6` | `5x8=40` | `C` | `var G, skew` | yes | `6` (`3`/`3`) | `6` | `0.370809` (`0.370809`) | `0.137767` (`0.124734`) | `0`/`0` |

*Notable `7×6 = 42` near-miss floor (`0.122986`, NOT zero-error):* Dropping Bob setting `0` of `Peres-33 7×7` leaves `36` uncovered words that are covered by adding `4` nonzero overlaps to Bob's remaining `e₀` basis (`nZ = 66` post-swap in `p33_7x6_donb_C_varG` pat `#1` and `p7i_7x6_donb_C_varG` pat `#5`, Schmidt `[0.577748, 0.577748, 0.576553]`, `rms = 0.047550`; `p33_7x6_donb_R_varG` pat `#2` `rms = 0.047218`, pat `#1` `max_z = 0.123786`, Schmidt `[0.578282, 0.577163, 0.576604]`). Notice both `p33_7x6_donb_C_varG` and `p7i_7x6_donb_C_varG` converge to the **exact same 6-digit floor `0.122986`** (sliding along the `P7(z)` circle!), corresponding to a hard nonzero residual (`|amp|² ≈ 0.015`, strictly NOT zero-error).

---

## 6. Scope Limits & File Inventory

- **Scope limits:** Both the `13,328`-tuple polyhedral sweep and the `202`-run targeted continuous/alternating synthesis are non-exhaustive (`[negative search]`); global existence of a `< 45` game (or `< 49` all-real game) remains **OPEN**. Short CG time limits (`1.5–4 s`) in `p7_delta_sweep`, `b6_theta_tet_sweep`, and Engine A report valid restricted LP upper bounds, not exact global `LP*` when un-converged.
- **Trusted verifier (stock Python 3.9.6, stdlib-only, zero repo imports):** `verify_peres_deform_r8.py`, `verify_all.sh`.
- **Exact certificate:** `certs/p7_imag_7x7_game_r8.json` (`ℚ(i√2)` `7×7 = 49` exact game).
- **Untrusted offline generators (never imported by verifier):** `run_jacobian_and_p7z.py`, `run_polyhedral_sweep.py`, `run_peres_synth.py`.
- **Archived JSON receipts:** `results/{p7_deform_and_jac,polyhedral_sweep,peres_synth}_r8.json`.
- **Checksums:** `SHA256SUMS`.
