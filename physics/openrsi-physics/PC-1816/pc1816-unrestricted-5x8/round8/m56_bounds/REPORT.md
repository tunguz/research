# PC-1816 Round 8 — `m = 5, 6` and General-`m` Antidistinguishability Inequalities, Exact Farkas No-Go Barriers, and Shared-Ray Exclusion Theorems (`m56_bounds`)

**Scope & Status:** All Round 8 deliverables for this slice live exclusively under `round8/m56_bounds/`. All frozen prior-round directories (`followup/`, `round3/`–`round7/`), sibling `round8/*` folders, `nonmax/results/cegar_*.json`, `RESULTS.md`, and `HANDOFF.md` are untouched. The general unrestricted `5×8` (`m = 5`) and `6×7` (`m = 6`) minimum-settings problems (beating Cabello's `5×9 = 45`, `literature`) remain **OPEN**.

Every claim below carries an explicit tag:
- `exact`: zero floating-point arithmetic in any proof step, replayed inside the sandbox by stock macOS `/usr/bin/python3 -B` (Python 3.9.6, stdlib only, assertions enabled, zero shared/repo imports),
- `numerical`: seed-logged floating-point optimization archived in `results/m56_bfgs_audit_r8.json` (non-load-bearing),
- `literature`: prior published baseline cited for comparison.

All decimal upper bounds in exact brackets are verified exact ceilings (`exact_val <= printed`) and all decimal lower bounds are verified exact floors (`printed <= exact_val`), matching [m56_exact_summary_r8.json](results/m56_exact_summary_r8.json) verbatim.

---

## Executive Summary

| Result | Scope (States / Dim / Alice & Bob POVMs) | Key Exact Statement / Metric | Label | Verifier / Receipt |
|---|---|---|---|---|
| **Outcome merging (`\|B\| -> m`)** | All pure/mixed states, all `ℂ^d`, all finite complex POVMs | Deterministic smallest-index tie-break preserves PSD, completeness, `M_k\|ψ_k⟩ = 0` (`m=5, \|B\|=7`: `7` multi-hits; `m=6, \|B\|=8`: `8` multi-hits) | `exact` | `verify_m56_bounds.py` Sec 1 |
| **Thms E1–E3 (`sr1`, `R`, `Spec-Even`)** | All `m >= 2`, all `ℂ^d`, all finite complex POVMs | `sr1 <= m(m-2)/2` (SOS, sharp at `W_{m,m}`); `0 <= R <= (m-1)I_d`, `0 <= U = S S^T <= (m-1)I_m`; `sr2 <= C(m-1,2)` (`Tr G^2 <= (m-2)/m`); `Tr((K-I)^4) = 2 sr4 + 4 sadj + 8 c4_re <= (m-2)((m-2)^3+1)` (sharp at `col(m-1,1)`) | `exact` | `verify_m56_bounds.py` Sec 1 |
| **Thm E4 (`Spec-Odd`, zero-calculus sharp `(m, d)`)** | All `2 <= d <= m`, odd `p >= 3` (`p=3,5,7,9` verified over `ℚ[vars]`) | `Tr((K-I)^p) <= (m-2)^p - (m-d_0) - (d_0-2)^p/(d_0-1)^{p-1}` (sharp at `W_{m,d_0}`). For `p=3`: **`ℂ^3` sharp `c3_re <= C(m-1,3) + 1/8`** (`m=5: 33/8`, `m=6: 81/8` ⇒ `Tr G^3 <= 33/80, 81/160`); **all-`ℂ^d` sharp `c3 <= C(m,3)((m-2)/(m-1))^3`** ⇒ **`Tr G^3 <= ((m-2)/(m-1))^3`, `λ_1(G) < (m-2)/(m-1)`** for all `d -> ∞` | `exact` | `verify_m56_bounds.py` Sec 1 |
| **Thm E5 (Newton/circle)** | All `m >= 3`, `ℂ^3` (`sr2+c3_re` all `ℂ^d`) | `sr2+c3_re <= C(m,3)`; `e_3((m-1)I_3-R) >= 0` (`sr2+2c3_re <= (m-1)(m-2)(2m-3)/6`: `1,5,14,30,55,91`); `e_3(R) >= 0`; `(x+y)^4+x^4+y^4 == 2(x^2+xy+y^2)^2` (every `s_1 = s_2+s_3` qutrit state lies on `Tr G^2 == 1/2`) | `exact` | `verify_m56_bounds.py` Sec 1 |
| **9 Zero-Slack All-`ℂ^d` SOS Certs** | `m = 4, 5, 6`, **all `ℂ^d` (`d >= 1`)**, all finite complex POVMs | **`fC2_m4 <= 32/27`**, **`c4_m4 <= 16/27`**, **`Q11_16_m4 <= 1`** (upgrades R5 `17/25` to sharp `11/16`!); **`M2_m5 <= 135/16`**, **`sp2_m5 <= 1215/256` ⇒ `Tr G^2 <= 9/16`**, **`c4_m5 <= 1215/256` ⇒ `Tr G^4 <= 81/256`**; **`M2_m6 <= 144/5`**, **`sp2_m6 <= 2304/125` ⇒ `Tr G^2 <= 16/25`**, **`c4_m6 <= 2304/125` ⇒ `Tr G^4 <= 256/625`** (`150` SPD blocks, `61,296 B` gz) | `exact` | `verify_m56_bounds.py` Sec 2 + `independent_verify_m56_ldl.py` + `cert_m56_sos_exact.json.gz` |
| **11 Exact `ℚ^3` Farkas No-Go Barriers** | Single-word `S_m`-invariant Born averaging (`m = 5`: 16 cstrs; `m = 6`: 23 cstrs) | Exact Pythagorean `ℚ^3` rays, `M_3(ℚ)` POVMs, `72` witnesses, strict positive slacks: rules out beating `λ_1 = 2/3` (`m=5`) & `18/25` (`m=6`, `ub=3` incl. all 3 op-Jensen UBs!), and (in the `ub=0` / `d_l=0` non-negative-LB cone) rules out beating `T5(5)` (`2/327`, even `3/500`) & `T5(6)` (`2/487`), or excluding `rank-2` (`I_2/2`) for `m=6` (full 20-feature cone) & for `m=5` without `sadj` (`7,317 B` gz) | `exact` | `verify_m56_bounds.py` Sec 3 + `independent_verify_m56_ldl.py` + `cert_farkas_barriers_q.json.gz` |
| **`ℂ^2`/`ℂ^3`/`ℂ^m` BFGS Audit + `m=5` `sadj` separation** | Single invariants (`m=4,5,6`) incl. mixed rank-2 `M_k`; 4-term qubit `c4` | Sharp `ℂ^3` BFGS matches `W_{m,3}` (`c3, m2, c4, fc2_sum`), `q_m` (`sp2 = 9/2, 18`), `col(m-1,1)` (`sr2, sadj`). For `m=5`, `c4 = 4/25 - f_sr2 + (29/30)f_sp2 + (2/5)f_sadj` separates `I_2/2` (`+1/600` vs BFGS `ℂ^2` max `+0.00058479`, gap `+0.00108188`); `ℂ^3` penalized lift crosses `λ_3 ~ 0.001887 < T5(5)` | `numerical` | `results/m56_bfgs_audit_r8.json` |
| **Thms SR-1–SR-8 (Shared-Ray Theorems)** | `m = 5, 6`, and general `m >= 2`; all `ℂ^3` states (and `ℂ^d` noted), all finite complex POVMs | `SR-1` (`(m-1)`-way ⇒ `G\|v⟩=0`, `W=∅` in `ℂ^3`), `SR-2` (`⟨v\|G\|w⟩=0` + Wielandt+`T5(m)`), `SR-3` (`λ_3, g_v < 0.261203875`), **`SR-4` (new 1-line `2×2` Cayley–Hamilton qubit exclusion `W=∅`!)**, `SR-5` (`\|⟨v\|w⟩\|^2 > 1/5` forbids `I_3/3`), `SR-6`, `SR-7`/`7a`/`7b`/`8` (both self-contained `Q_{11/16}` & SHA-256-pinned R6 `Thm C2`) | `exact` | `verify_m56_bounds.py` Sec 4 |
| **Live & Excluded Controls + Neg Ctrls** | `E57` (57 rays, 22 ONBs), `Real 5×11`, `F7`, `ℂ^4` | `9/9` live exact word-coverage controls (`0` uncovered, incl. shared-ray `m=5,6,9`), `4/4` excluded `E57` templates, `ℂ^4` `SR-1` rank-3 sharpness; **`42 + 15 = 57` hostile negative controls** + `4` `-O`/`PYTHONOPTIMIZE` CLI checks | `exact` | `verify_m56_bounds.py` Secs 5–6 + `independent_verify_m56_ldl.py` + `verify_all.sh` |

**One-command sandboxed replay** (stock macOS `/usr/bin/python3 -B`, Python 3.9.6 stdlib only, `~11 s` total wall time):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/m56_bounds
bash verify_all.sh
```

---

## 1. Convention, Outcome Merging, and General-`m` Elementary / Spectral Theorems (`exact`)

### 1.1 Setup & Outcome Merging (`|B| -> m`)
For any bipartite state `ρ >= 0` (`Tr ρ = 1`) on `ℂ^d_A ⊗ ℂ^{d_B}_B` with Alice reduced state `G := Tr_B(ρ)` (`G >= 0, Tr G = 1`; pure/mixed, rank-deficient allowed, arbitrary finite ancilla `d_B`) and `m` finite-outcome complex Alice POVMs `E_x = {E_{x,a}}` (`E_{x,a} >= 0, ∑_a E_{x,a} = I_d`), spectral-decomposing each nonzero `E_{x,a}` into positive rank-1 terms and discarding zero-probability outcomes (`p = ⟨u|G|u⟩ = 0 => G|u⟩ = 0`) leaves steered unit vectors `|ψ_{x,r}⟩ = G^{1/2}|u_{x,r}⟩ / √p_{x,r}` satisfying `E[|ψ_x⟩⟨ψ_x|] = G`. Every Alice word `w` with nonzero probability must be antidistinguished by some finite complex Bob POVM `{F_b}` (`F_b >= 0, ∑_b F_b = I_d`, each `F_b` annihilating at least one `|ψ_k⟩`). Assigning each `F_b` to the **smallest** index `k(b) ∈ {0, ..., m-1}` with `F_b|ψ_{k(b)}⟩ = 0` and summing `M_k := ∑_{b: k(b)=k} F_b` produces an `m`-outcome opposing POVM (`M_k >= 0, ∑_{k=0}^{m-1} M_k = I_d, M_k|ψ_k⟩ = 0`). Verified in `verify_m56_bounds.py` Sec 1 with explicit multi-hit tie-break controls: `m = 5, |B| = 7` (`7` multi-hit effects) and `m = 6, |B| = 8` (`8` multi-hit effects).

Define:
- Gram matrix `K_{ij} := ⟨ψ_i|ψ_j⟩` (`K >= 0, diag(K) = 1, rank(K) <= d_0 := min(d, m)`), `A := K - I_m`, overlap moduli `r_{ij} := |K_{ij}|`, and frame operator `R := ∑_{k=0}^{m-1} |ψ_k⟩⟨ψ_k|`.
- Nonnegative Cauchy–Schwarz factor `S_{ik} := √⟨ψ_i|M_k|ψ_i⟩ >= 0` (`S_{ii} = 0`, `n_i := ∑_{k!=i} S_{ik}^2 = 1`) and `U := S S^T >= 0` (`U_{ii} = 1, U_{ij} >= 0`). Since `M_i|ψ_i⟩ = M_j|ψ_j⟩ = 0`, Cauchy–Schwarz yields **`r_{ij} = |∑_{k!=i,j} ⟨ψ_i|M_k|ψ_j⟩| <= ∑_{k!=i,j} S_{ik} S_{jk} = U_{ij}`**.

### 1.2 Theorems E1–E5 (`exact`, verified over `ℚ` / `ℚ[vars]`)

- **Theorem E1 (Exact linear overlap sum, all `m >= 2`, all `ℂ^d`):**
  `sr1(ψ) := ∑_{i<j} r_{ij} <= sr1(U) <= m(m - 2)/2`, sharp at **`W_{m,m}`**: `|ψ_k⟩ = (1 - e_k)/√(m-1)`, `M_k = |e_k⟩⟨e_k|`, `r_{ij} = (m-2)/(m-1)`.
  *Proof (exact `ℚ[s]` SOS verified for `m = 3..6`):* `(m-2)∑_i n_i - 2 sr1(U) == ∑_{p=0}^{m-1} ∑_{i<j, i,j!=p} (S_{ip} - S_{jp})^2 >= 0`.

- **Theorem E2 (Operator upper bounds, all `m >= 2`, all `ℂ^d`):**
  1. `0 <= R <= (m - 1) I_d`: for any `|v⟩ = α|ψ_k⟩ + |w⟩` (`w ⊥ ψ_k`), `M_k|ψ_k⟩ = 0` and `M_k <= I_d` give `⟨v|M_k|v⟩ = ⟨w|M_k|w⟩ <= ‖w‖^2 = ⟨v|(I_d - |ψ_k⟩⟨ψ_k|)|v⟩`; sum over `k = 0..m-1`. Thus `K` has `d_0 = min(d, m)` eigenvalues `ν_1, ..., ν_{d_0} ∈ [0, m-1]` summing to `m`, and `m - d_0` zero eigenvalues.
  2. `0 <= U = S S^T <= (m - 1) I_m`: `U` and `S^T S` share nonzero eigenvalues, and for unit `z ∈ ℝ^m`, `(m-1)∑ z_k^2 - z^T(S^T S)z == ∑_i ∑_{a<b!=i} (S_{ia}z_b - S_{ib}z_a)^2 >= 0` (verified symbolically for `m = 3, 4`).

- **Theorem E3 (`Spec-Even`, all `m >= 2`, all `ℂ^d`):**
  For `A = K - I_m` (exact complex `ℚ[i]` Hermitian identities checked for `m = 3..6`) and even `p ∈ {2, 4}` (exact pure-SOS convexity identities in `ℚ[a, b, d]`, e.g. `(a+d)^4+(b-d)^4-a^4-b^4 == 2d(a-b+d)[(a+b)^2+(a+d/2)^2+(b-d/2)^2+d^2/2]`):
  - `p = 2`: `Tr(A^2) = 2 sr2 <= (m-1)(m-2)` ⇒ **`sr2 <= C(m-1, 2)`** ⇒ **`Tr(G^2) <= (m-2)/m`** (sharp at `col(m-1, 1)`).
  - `p = 4`: **`Tr(A^4) = 2 sr4 + 4 sadj + 8 c4_re <= (m-2)((m-2)^3 + 1)`** (sharp at `col(m-1, 1)`; identical modulus inequality holds for `U - I_m`). Born-averaging via Jensen (`E[r_{ij}^4] >= (Tr G^2)^2`, `E[r_{ij}^2 r_{ik}^2] = E_i[⟨ψ_i|G|ψ_i⟩^2] >= (Tr G^2)^2`) and `E[c4_re] = 3 C(m, 4) Tr(G^4)` yields:
    $$m(m-1)(2m-3)(\operatorname{Tr} G^2)^2 + m(m-1)(m-2)(m-3)\operatorname{Tr}(G^4) \le (m-2)\bigl((m-2)^3 + 1\bigr).$$
    *(Explicitly: `m=3`: `18(Tr G^2)^2 <= 2`; `m=4`: `60(Tr G^2)^2 + 24 Tr(G^4) <= 18` [`λ_1 < 0.645379` in `ℂ^3`, **zero SDP!**]; `m=5`: `140(Tr G^2)^2 + 120 Tr(G^4) <= 84`; `m=6`: `270(Tr G^2)^2 + 360 Tr(G^4) <= 260`.)*

- **Theorem E4 (`Spec-Odd`, zero-calculus sharp general-`(m, d)` theorem):**
  For **every** `m >= 2`, `d >= 2` (`d_0 := min(d, m)`), and **every** odd `p = 2k + 1 >= 3` (verified via zero-calculus exact polynomial factorizations in `ℚ[vars]` for `p = 3, 5, 7, 9` and `2 <= d_0 <= m <= 10`):
  $$\operatorname{Tr}\bigl((K - I_m)^p\bigr) \le (m - 2)^p - (m - d_0) - \frac{(d_0 - 2)^p}{(d_0 - 1)^{p-1}}.$$
  *Proof (zero calculus):* Write `q` for the count of eigenvalues `ν_a > 1` among `{ν_1, ..., ν_{d_0}}`. (1) If `q = 0`, `m = d_0` and `ν_a = 1`, giving `0`. (2) If `q >= 2`, shifting two eigenvalues in `(1, m-1)` outward increases `∑(ν_a - 1)^p` by `(a+d)^p+(b-d)^p-a^p-b^p = d ∑_{j=0}^{p-1}[(a+d)^j a^{p-1-j} - b^j(b-d)^{p-1-j}] >= 0` until `q = 1`. (3) For `q = 1` (`ν_1 = t = 1 + u`, `u ∈ [m-d_0, m-2]`, `y_a = 1 - ν_a ∈ [0, 1]` for `a >= 2`), tangent-line Jensen `y^p - ȳ^p - p ȳ^{p-1}(y-ȳ) = (y-ȳ)^2 ∑_{j=0}^{p-2}(j+1)ȳ^j y^{p-2-j} >= 0` bounds `∑_{a=2}^{d_0} (-y_a)^p <= -(d_0-1)ȳ^p`. (4) Finally, with `A = m-2 >= C = (d_0-2)/(d_0-1) >= 0` and `B = u >= D = (u-(m-d_0))/(d_0-1) >= 0` (`C-D = (A-B)/(d_0-1)`), `g_p(A) - g_p(B) = (A-B) ∑_{j=0}^{p-1}(A^j B^{p-1-j} - C^j D^{p-1-j}) >= 0`. (For `d_0 = m, p = 3`, also `4(m-1)^2(g(m-1)-g(t)) == m(m-2)(m-1-t)[(2t+m-4)^2 + 3(m-2)^2] >= 0`.)
  *Sharpness:* Attained for **every** `2 <= d_0 <= m` by **`W_{m, d_0}`**: `|ψ_k⟩ = (1 - e_k)/√(d_0-1)` (`k < d_0`, `M_k = |e_k⟩⟨e_k|`) and `|ψ_k⟩ = 1/√d_0` (`k >= d_0`, `M_k = 0`), whose frame operator `R_{m,d_0} = (1/(d_0-1))I_{d_0} + ((d_0-2)/(d_0-1) + (m-d_0)/d_0)J_{d_0}` has exact spectrum `(m-1, 1/(d_0-1)^{d_0-1})`.
  *Corollaries (`p = 3`, `Tr((K-I)^3) = 6 c3_re` and `Tr((U-I)^3) = 6 c3`):*
  1. **Sharp `ℂ^3` (`d_0 = 3`):** **`c3_re(ψ) <= C(m-1, 3) + 1/8`** (`m=3..7`: `1/8, 9/8, 33/8, 81/8, 161/8`) ⇒ **`Tr(G^3) <= (m-3)/m + 3/(4m(m-1)(m-2))`** (`m=4: 9/32`, `m=5: 33/80`, `m=6: 81/160`).
  2. **Sharp all-`ℂ^d` modulus (`U = S S^T`):** **`c3(ψ) <= C(m, 3)((m-2)/(m-1))^3`** ⇒ **`Tr(G^3) <= ((m-2)/(m-1))^3`** ⇒ **`λ_1(G) < (m-2)/(m-1)` in every Hilbert space `ℂ^d` (`d -> ∞`)**!

| `m` | `sr1` max | `sr2` max | `Tr G^2` (`sr2`) | `λ_1` (`sr2`: `ℂ^3` / `ℂ^m` / `ℂ^∞`) | `c3_re` `ℂ^3` max | `Tr G^3` (`ℂ^3`) | `λ_1` (`c3_re`, `ℂ^3`) | `c3` all-`ℂ^d` max | `Tr G^3` (all `ℂ^d`) | `λ_1` (`c3`: `ℂ^3` / `ℂ^m` / `ℂ^∞`) | `λ_1` (`p=4`: `ℂ^3` / `ℂ^m`) |
|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---|---|
| 3 | `3/2` | `1` | `1/3` | `0.333334` / `0.333334` / `0.577351` | `1/8` | `1/8` | `0.427373` | `1/8` | `1/8` | `0.427373` / `0.427373` / `1/2` | `0.333334` / `0.333334` |
| 4 | `4/1` | `3` | `1/2` | `0.666667` / `0.683013` / `0.707107` | `9/8` | `9/32` | `0.646495` | `32/27` | `8/27` | `0.659159` / `0.663476` / `2/3` | `0.645379` / `0.659398` |
| 5 | `15/2` | `6` | `3/5` | `0.754971` / `0.765686` / `0.774597` | `33/8` | `33/80` | `0.741806` | `135/32` | `27/64` | `0.747611` / `0.749417` / `3/4` | `0.741586` / `0.748186` |
| 6 | `12/1` | `10` | `2/3` | `0.804738` / `0.812164` / `0.816497` | `81/8` | `81/160` | `0.795877` | `256/25` | `64/125` | `0.798941` / `0.799833` / `4/5` | `0.795803` / `0.799342` |
| 7 | `35/2` | `15` | `5/7` | `0.837286` / `0.842712` / `0.845155` | `161/8` | `23/40` | `0.830970` | `4375/216` | `125/216` | `0.832772` / `0.833272` / `5/6` | `0.830938` / `0.833040` |

- **Theorem E5 (Newton identities & condition-`(i)` circle):**
  - `Tr(R^3) <= (m-1)^3 + 1` gives `sr2 + c3_re <= C(m, 3)` (sharp at `col(m-1, 1)`).
  - In `ℂ^3`, `e_3((m-1)I_3 - R) >= 0` yields `sr2 + 2 c3_re <= (m-1)(m-2)(2m-3)/6 = ∑_{k=1}^{m-2} k^2` (`m = 3..8`: `1, 5, 14, 30, 55, 91`, sharp at `col(m-1, 1)`; `m=3` is 1-line real-part CFS!), while `e_3(R) = C(m,3) - (m-2)sr2 + 2 c3_re >= 0` has exact `E_Born[e_3(R)] = 6 C(m,3) λ_1 λ_2 λ_3` (`= 0` on `rank(G) <= 2`).
  - Exact identity `(x + y)^4 + x^4 + y^4 == 2(x^2 + x y + y^2)^2` in `ℚ[x, y]`: setting `s_1 = s_2 + s_3` (`s_1^2+s_2^2+s_3^2 = 2(s_2^2+s_2 s_3+s_3^2) = 1`) proves **every** boundary state of condition `(i)` (`s_1 = s_2 + s_3`) in `ℂ^3` satisfies **`Tr(G^2) == 1/2` identically** (explaining why single-invariant `Tr G^2` bounds for `m >= 5` improve over `s_1 < ∑_{i>=2} s_i` only for `d >= 4`, where `s_1 = ∑_{i>=2} s_i` permits `λ_1 = (d-1)/d` and `Tr G^2 = (d-1)/d -> 1`).

---

## 2. Exact Zero-Slack All-`ℂ^d` Young-Symmetrizer SOS Certificates (`exact`)

In [cert_m56_sos_exact.json.gz](certs/cert_m56_sos_exact.json.gz) (`61,296 B`, SHA-256 `5b07e10bda466f6606565841ccf644ca7d5f55a3f3abdab15c0445cfc78dee44`), generated offline by [build_m56_sos_certs.py](build_m56_sos_certs.py), we certify **9 exact zero-slack sharp polynomial inequalities** over all `m × m` zero-diagonal real matrices `S` with unit rows (`n_i = ∑_{a!=i} S_{ia}^2 = 1`, `U = S S^T`), hence over **all `m` antidistinguishable pure states in every Hilbert space `ℂ^d` (`d >= 1`) and all finite complex opposing POVMs** (with **zero** sign assumption on `S_{ia}`!).

### 2.1 Representation-Theory-Free Verification Soundness
Although Young symmetrizers and `(ℤ_2)^m` column-parity splitting (`mask ∈ {0, 3, 15}`) were used offline to compress the SDP, **neither standalone verifier relies on representation theory or Schur's lemma**. Each certificate stores exact sparse integer matrices `V_b ∈ ℤ^{n_b × r_b}`, exact positive integer denominators `D_b > 0`, exact symmetric integer matrices `C_b ∈ ℤ^{r_b × r_b}` (strictly positive definite after exact integer facial reduction of the `W_{m,m}` and—for `Q11_16_m4`—`col(2,2)` tight nullspaces), and exact rational basis weights `c_r ∈ ℚ` (`∑ c_r == rhs`). Defining
$$h(s) := \sum_b m_b(s)^T V_b \frac{C_b}{D_b} V_b^T m_b(s) \ge 0, \qquad F(s) := \frac{1}{m!} \sum_{g \in S_m} h(g \cdot s) \ge 0,$$
both `F(s)` and the target `T(s) := ∑ c_r B_r(s) - f(s)` are `S_m`-invariant polynomials in `ℚ[s_{ia}]`. For every `S_m`-orbit `O` of monomials, `∑_{μ∈O} [μ] F == ∑_{μ∈O} [μ] h`, so checking exact `ℚ` orbit-sum equality `∑_{μ∈O} [μ] h == ∑_{μ∈O} [μ] T` across every orbit `O` establishes **`F(s) == T(s)` identically for every monomial in `ℚ[s_{ia}]`**. Moreover, `verify_m56_bounds.py` directly evaluates `∑_{g∈S_m} h(g·s_0) == m! T(s_0)` on an asymmetric integer matrix `s_0` for `fC2_m4`, `c4_m4`, `Q11_16_m4`, `M2_m5`, and `sp2_m5`.

| Cert Name | `m` | Deg in `s` | Inequality (`exact`, **0 slack**) | Sharp Witness | Blocks | Max Dim | Max Bits | Total / NZ Orbits |
|---|---:|---:|---|---|---:|---:|---:|---:|
| `fC2_m4` | 4 | 8 | `sp2(4) + c4(4) <= 32/27` *(upgrades R5 `1.185564`)* | `W_{4,4}` | 13 | 8 | 43 | 82 / 55 |
| `c4_m4` | 4 | 8 | `c4(4) <= 16/27` | `W_{4,4}` | 13 | 8 | 41 | 82 / 53 |
| `Q11_16_m4` | 4 | 8 | `sp2(4) + (11/16) c4(4) <= 1/1` *(upgrades R5 `17/25`)* | `W_{4,4}` & `col(2,2)` | 13 | 6 | 40 | 82 / 55 |
| `M2_m5` | 5 | 4 | `M_2(5) <= 135/16` | `W_{5,5}` | 7 | 8 | 72 | — / 7 |
| `sp2_m5` | 5 | 8 | **`sp2(5) <= 1215/256`** | `W_{5,5}` | 18 | 14 | 87 | 181 / 92 |
| `c4_m5` | 5 | 8 | **`c4(5) <= 1215/256`** | `W_{5,5}` | 18 | 14 | 89 | 181 / 98 |
| `M2_m6` | 6 | 4 | `M_2(6) <= 144/5` | `W_{6,6}` | 10 | 9 | 90 | — / 8 |
| `sp2_m6` | 6 | 8 | **`sp2(6) <= 2304/125`** | `W_{6,6}` | 29 | 16 | 154 | 248 / 114 |
| `c4_m6` | 6 | 8 | **`c4(6) <= 2304/125`** | `W_{6,6}` | 29 | 16 | 144 | 248 / 124 |
| **Total** | | | **9 sharp all-`ℂ^d` zero-slack theorems** | | **150** | **16** | **154** | |

### 2.2 Universal All-`ℂ^d` Born-Averaged State Bounds (`exact`)
Using `E_Born[sp2(m)] = 3 C(m, 4) (Tr G^2)^2` and `E_Born[c4(m)] >= E_Born[c4_re(m)] = 3 C(m, 4) Tr(G^4)` (zero-probability outcomes drop identically):

- **`m = 4` (`Q11_16_m4 <= 1`, sharp `ℂ^4` exponent, zero slack):** **`48 (Tr G^2)^2 + 33 Tr(G^4) <= 16`**
  - Strictly excludes every `rank(G) <= 2` state (`diag(1/2, 1/2, 0)` gives ratio **`129/128 > 1`**).
  - In `ℂ^3` (strict unimodality verified symbolically via discriminant `< 0`): **`λ_1(G) < 0.634531149`** (root in `(0.634531148, 0.634531149)`), **`λ_3(G) > 0.001946468`** (root in `(0.001946468, 0.001946469)`, upgrading Round 5 all-`ℂ^d` `Thm U1b` `0.001247` by `1.56×`).
  - In `ℂ^4`: **`λ_1(G) < 0.647426022`** (root in `(0.647426021, 0.647426022)`, vs `s_1 < ∑ s_i`'s `3/4 = 0.75`). In `ℂ^∞`: **`λ_1(G) <= 2/3`** (`81 (2/3)^4 = 16`, strict `< 2/3` for `rank(G) >= 2`).
- **`m = 5` (`sp2_m5 <= 1215/256` & `c4_m5 <= 1215/256`):**
  - **`Tr(G^2) <= 9/16`** (`0.5625`, strictly beating `sr2`'s `3/5 = 0.600` in **every** `ℂ^d`!) and **`Tr(G^4) <= 81/256`**.
  - Exact `λ_1(G)` upper bounds (`Tr G^2 <= 9/16`):
    - `ℂ^3`: `< 0.724201314` `(0.724201313, 0.724201314)` *(note: condition `(i)` already enforces `λ_1 < 2/3` in `ℂ^3`)*
    - **`ℂ^4`: `< 0.734122919`** `(0.734122918, 0.734122919)` *(beats `s_1 < ∑ s_i`'s `3/4 = 0.750`!)*
    - **`ℂ^5`: `< 0.738516481`** `(0.738516480, 0.738516481)` *(beats `s_1 < ∑ s_i`'s `4/5 = 0.800`!)*
    - **`ℂ^∞`: `< 3/4`** (`0.750`).
- **`m = 6` (`sp2_m6 <= 2304/125` & `c4_m6 <= 2304/125`):**
  - **`Tr(G^2) <= 16/25`** (`0.640`, strictly beating `sr2`'s `2/3` in **every** `ℂ^d`!) and **`Tr(G^4) <= 256/625`**.
  - Exact `λ_1(G)` upper bounds (`Tr G^2 <= 16/25`):
    - `ℂ^3`: `< 0.785488666` `(0.785488665, 0.785488666)`
    - `ℂ^4`: `< 0.790832692` `(0.790832691, 0.790832692)`
    - **`ℂ^5`: `< 0.793295879`** `(0.793295878, 0.793295879)` *(beats `s_1 < ∑ s_i`'s `4/5 = 0.800`!)*
    - **`ℂ^6`: `< 0.794714790`** `(0.794714789, 0.794714790)` *(beats `s_1 < ∑ s_i`'s `5/6`!)*
    - **`ℂ^∞`: `< 4/5`** (`0.800`).

*(Note: For comparison, `T5(5)` gives `s_3/s_1 > 2/19`, `λ_3 > 2/327 ≈ 0.006116207` and `T5(6)` gives `s_3/s_1 > 2/23`, `λ_3 > 2/487 ≈ 0.004106776` in `ℂ^3`, verified in Round 7 `t5_step6`.)*

---

## 3. Exact `ℚ^3` Farkas No-Go Barriers (`exact`) & `ℂ^3` Frontier Audit (`numerical`)

### 3.1 Exact Rational Single-Word Born-Averaging No-Go Barriers (`exact`)
Consider any candidate single-word `S_m`-invariant inequality `c_0 + ∑_j a_j f_j(ψ) + ∑_k b_k g_k(ψ) - ∑_l d_l h_l(ψ) <= 0` (`a_j ∈ ℝ`, `b_k >= 0`, `d_l >= 0`) intended to exclude a qutrit marginal `G` via POVM-independent Born-averaging:
- **Exact cycle-trace equalities (`eq`, any sign `a_j`):**
  - `m = 5` (`6`): `f_sr2 [Tr G^2]`, `f_sp2 [(Tr G^2)^2]`, `f_c3r [Tr G^3]`, `f_c4r [Tr G^4]`, `f_m23r [Tr G^2 Tr G^3]`, `f_c5r [Tr G^5]`.
  - `m = 6` (`10`): the 6 above plus `f_sp3 [(Tr G^2)^3]`, `f_m24r [Tr G^2 Tr G^4]`, `f_m33r [(Tr G^3)^2]`, `f_c6r [Tr G^6]`.
- **Jensen / modulus lower-bound features (`lb`, `b_k >= 0`):**
  - `m = 5` (`7`): `f_sadj [(Tr G^2)^2]`, `f_sr4 [(Tr G^2)^2]`, `f_k13 [(Tr G^2)^3]`, `f_c3m [Tr G^3]`, `f_c4m [Tr G^4]`, `f_m23m [Tr G^2 Tr G^3]`, `f_c5m [Tr G^5]`.
  - `m = 6` (`10`): the 7 above plus `f_m24m [Tr G^2 Tr G^4]`, `f_m33m [(Tr G^3)^2]`, `f_c6m [Tr G^6]`.
- **Operator-Jensen upper-bound features (`ub`, `d_l >= 0`, blocking negative coefficients on `sadj, sr4, k13`):**
  - `f_sadj <= Tr(G^3)`, `f_sr4 <= Tr(G^2)`, `f_k13 <= Tr(G^4)`.

By Farkas' lemma, if there exist antidistinguishable `m`-tuples `ψ^{(t)}` in `ℚ^3` (hence `ℝ^3 ⊂ ℂ^3 ⊂ ℂ^d`) with exact opposing POVMs `M^{(t)}_r ∈ M_3(ℚ)` (`M_r >= 0, ∑ M_r = I_3, M_r|ψ_r⟩ = 0`) and weights `p_t > 0, ∑ p_t = 1` such that `∑ p_t f_j(ψ^{(t)}) == eq_j(G)`, `∑ p_t g_k(ψ^{(t)}) >= lb_k(G)`, and `∑ p_t h_l(ψ^{(t)}) <= ub_l(G)`, then **no** such inequality can separate `G`.

In [cert_farkas_barriers_q.json.gz](certs/cert_farkas_barriers_q.json.gz) (`7,317 B`, SHA-256 `49bb3ba1bd410387ad1f234659b859df48b04e925d34c2bf999a02b4f506d06d`), **every single witness ray is a Pythagorean rational unit vector `a^2 + b^2 + c^2 = d^2` (zero square roots!)** with explicit `M_3(ℚ)` POVMs and **strict positive slack `> 0`** on every active inequality:

| Barrier Name | `m` | Marginal `diag(G)` | `\|supp\|` | `eq / lb / ub` | Exact `min_slack` (`>=`) | Implication (`exact`) |
|---|---:|---|---:|---:|---:|---|
| `m5_lam1_2_3` | 5 | `(2/3, 1/6, 1/6)` | 6 | `6 / 7 / 3` | `0.003123093` | Cannot beat cond. `(i)` `λ_1 < 2/3` (even w/ op-Jensen UBs!) |
| `m5_t5_exact_2_327` | 5 | `(325/654, 325/654, 2/327)` | 6 | `6 / 7 / 0` | `0.000527130` | Cannot match exact `T5(5)` boundary `λ_3 = 2/327` |
| `m5_below_t5_6_1000` | 5 | `(497/1000, 497/1000, 3/500)` | 6 | `6 / 7 / 0` | `0.000486688` | Cannot reach `λ_3 = 0.006 < T5(5)` |
| `m5_rank2_no_sadj` | 5 | `(1/2, 1/2, 0/1)` | 4 | `6 / 6 / 0` | `0.000504274` | Dropping **only `sadj`** loses `rank-2` separation for `m=5` |
| `m5_I3_over_3` | 5 | `(1/3, 1/3, 1/3)` | 7 | `6 / 7 / 0` | `0.018818149` | Interior control (`I_3/3`) |
| `m6_lam1_2_3` | 6 | `(2/3, 1/6, 1/6)` | 7 | `10 / 10 / 3` | `0.014310459` | Cannot beat cond. `(i)` `λ_1 < 2/3` (w/ all 3 UBs!) |
| `m6_lam1_7_10` | 6 | `(7/10, 3/20, 3/20)` | 7 | `10 / 10 / 3` | `0.009565557` | Cannot beat `λ_1 = 0.70` (w/ all 3 UBs!) |
| `m6_lam1_72_100` | 6 | `(18/25, 7/50, 7/50)` | 7 | `10 / 10 / 3` | `0.004699043` | Cannot beat `λ_1 = 0.72` (w/ all 3 UBs!) |
| `m6_rank2_full` | 6 | `(1/2, 1/2, 0/1)` | 5 | `10 / 10 / 0` | `0.009289978` | **Full 20-feature cone cannot exclude `rank-2` (`I_2/2`)!** |
| `m6_t5_exact_2_487` | 6 | `(485/974, 485/974, 2/487)` | 8 | `10 / 10 / 0` | `0.011214877` | Cannot match exact `T5(6)` boundary `λ_3 = 2/487` |
| `m6_I3_over_3` | 6 | `(1/3, 1/3, 1/3)` | 9 | `10 / 10 / 0` | `0.016605587` | Interior control (`I_3/3`) |

*(Total: `72` exact rational witnesses. Note on `ub = 0` vs `ub = 3`: all 4 `λ_1` barriers enforce `ub = 3` [blocking negative coefficients `d_l > 0` via the 3 operator-Jensen UBs], whereas the `T5`, `rank-2`, and `I_3/3` barriers set `ub = 0` [`d_l = 0`, ruling out all inequalities using the standard non-negative-weight Jensen/modulus lower bounds]; at `I_2/2` and `I_3/3`, `E[f_sadj]` has `(Tr G^2)^2 == Tr(G^3)` and `E[f_k13]` has `(Tr G^2)^3 == Tr(G^4)` identically, collapsing the LB/UB interval to a point.)*

### 3.2 `ℂ^3` vs `ℂ^m` BFGS Audit & `m = 5` `sadj` Rank-2 Separation (`numerical`, `seed = 20260808`)
Archived in [m56_bfgs_audit_r8.json](results/m56_bfgs_audit_r8.json) (`3,489 B`, `15.82 s`), checking both rank-1 and mixed rank-2 opposing POVMs in `ℂ^3`:

| `m` | Invariant | `U = S S^T` BFGS max (`ℂ^m`) | `ℂ^3` BFGS max | Attaining `ℂ^3` family |
|---:|---|---:|---:|---|
| 4 | `sr2` / `c3_re` / `c3_mod` / `m2` / `sp2` / `c4_mod` / `fc2_sum` / `sadj` | `3.0` / — / `1.18518519` / `1.33333333` / `1.0` / `0.59259259` / — / — | `3.0` / `1.125` / `1.125` / `1.22474487` / `1.0` / `0.5` / `1.0` / `3.0` | `col(3,1)`, `W_{4,3}`, `col(2,2)` |
| 5 | `sr2` / `c3_re` / `c3_mod` / `m2` / `sp2` / `c4_mod` / `fc2_sum` / `sadj` | `6.0` / — / `4.21875` / `8.4375` / `4.74609375` / `4.74609375` / — / — | `6.0` / `4.125` / `4.125` / `7.94948974` / `4.5` / `4.33333333` / `8.75` / `12.0` | `col(4,1)`, `W_{5,3}`, `q_5` |
| 6 | `sr2` / `c3_re` / `c3_mod` / `m2` / `sp2` / `c4_mod` / `fc2_sum` / `sadj` | `10.0` / — / `10.24` / `28.8` / `18.432` / `18.432` / — / — | `10.0` / `10.125` / `10.125` / `27.52270384` / `18.0` / `17.5` / `35.25` / `30.0` | `col(5,1)`, `W_{6,3}`, `q_6` |

*(For `m = 6`, `U = S S^T` also gave `m3 = 7.68` [`192/25`] and `sp3 = 3.93216` [`12288/3125`], sharp at `W_{6,6}`. Note `q_m := (|0⟩, |1⟩, |+⟩^{m-2}) ∈ ℝ^2` attains `sp2 = 9/2` [`m=5`] and `18` [`m=6`]; `c3_re` maxima `9/8, 33/8, 81/8` are proved `exact` in Thm E4 above, while `m=5,6` `ℂ^3` maxima of `m2, sp2, c4_mod, fc2_sum` remain `numerical` conjectures.)*

**Sharp contrast at `rank(G) = 2` (`m = 5` vs `m = 6`):** While `m6_rank2_full` proves `I_2/2` cannot be separated for `m = 6` and `m5_rank2_no_sadj` proves `I_2/2` cannot be separated for `m = 5` without `sadj`, **adding `sadj` DOES separate `I_2/2` for `m = 5`** (`numerical`). Define `c4 := 4/25 - f_sr2 + (29/30) f_sp2 + (2/5) f_sadj`.
- Exact `ℚ` evaluations (`verify_m56_bounds.py` Sec 3, `exact`): `E_Born(I_2/2) = 1/600` (`0.00166667`), `q_5 = 0`, `(|0⟩,|0⟩,|1⟩,|1⟩,|+⟩) = 0`, `col(4,1) = -13/150`, `col(3,2) = -1/150`, while in `ℂ^3`/`ℂ^5` unpenalized `c4` goes positive: `W_{5,3} = 59/10800` (`0.00546296`), `o_5 := (|0⟩,|0⟩,|1⟩,|1⟩,|2⟩) = 11/450`, `W_{5,5} = 1149/38400`.
- Pure-qubit (`ℂ^2`, `60` BFGS restarts, `numerical`): `max c4 = 0.00058479`, net positive gap vs `I_2/2` = **`0.00108188 > 0`**.
- Penalized `ℂ^3` lift `1593/10000 - f_sr2 + (29/30) f_sp2 + (2/5) f_sadj - (1/100) e_3(R)` (`E_Born(I_2/2) = 0.00096667`): max across all `11` rank-1 & mixed rank-2 opposing POVM profiles (`1,000` random samples each, `numerical`) is `-0.00821685` (at `[2, 1, 1, 0, 0]`), crossing `0` at `λ_3 ≈ 0.001887` — consistent with the exact Farkas barrier `m5_below_t5_6_1000` (`0.006 < T5(5) = 2/327`).

---

## 4. Exact `m = 5, 6` and General-`m` Shared-Ray Exclusion & State-Pinning Theorems (`exact`)

All theorems below hold for **all** pure and mixed shared states (including rank-deficient marginals and arbitrary finite ancilla `d_B`) and **all** finite-outcome complex Alice and Bob POVMs. Unless explicitly marked **"weight-1"** (`E_w = |w⟩⟨w|`, as in any projective basis containing `|w⟩`), every shared rank-1 ray may carry **any positive POVM weight** `w_v ∈ (0, 1]`. Every `m -> 4` theorem (`SR-7`–`SR-8`) is verified in **two** forms: (a) **self-contained all-`ℂ^d`** using our Round 8 `Q11_16_m4 <= 1`, and (b) **sharper `ℂ^3`** using Round 6 exact `Thm C2` (`f_{C2} <= 1`, read-only SHA-256 pinned to `round6/rigidity_c2/certs/cert_c2_exact_t1.json.gz`, `63,394 B`, `e8b98c05005976003f97b3a10fc1e5588eff25ddd87a9c0c5ab85f4433acdea8`).

- **Theorem SR-1 (`(m-1)`-way shared ray `|v⟩`, `m >= 2`):** Outcome merging `m -> 2` gives `E[r_{v,u}^2] = (G^2)_{vv}/g_v = 0`, forcing **`G|v⟩ = 0`** in **all `ℂ^d`**. In `ℂ^3`, condition `(i)` (`rank(G) = 3`) yields **`W = ∅`** (`m=5`: 4-way; `m=6`: 5-way). *Sharpness in `ℂ^4`:* `G = diag(1/3, 1/3, 1/3, 0)` with Hesse MUBs `⊕ |e_3⟩` satisfies `G|e_3⟩ = 0` and excludes all `81/81` nonzero-probability words.
- **Theorem SR-2 (`a`-way `|v⟩` + disjoint `(m-a)`-way `|w⟩`, `1 <= a <= m-1`):** `m -> 2` forces **`⟨v|G|w⟩ = 0`** (`m=5`: `(3,2), (4,1)`; `m=6`: `(3,3), (4,2), (5,1)`). Forbids `I_d/d` whenever `⟨v|w⟩ != 0`. By Wielandt's inequality `|⟨v|w⟩| <= (λ_1 - λ_3)/(λ_1 + λ_3)` combined with `T5(m)` (`s_3/s_1 > 2/(4m-1) => λ_3/λ_1 > 4/(4m-1)^2`), **`W = ∅` in `ℂ^3` whenever `|⟨v|w⟩| >= ((4m-1)^2 - 4)/((4m-1)^2 + 4)`**:
  - `m = 3`: `117/125` (`0.936000`); `m = 4`: `221/229` (`0.965066`); **`m = 5`: `357/365` (`0.978083`)**; **`m = 6`: `525/533` (`0.984991`)**; `m = 7`: `725/733` (`0.989086`).
- **Theorem SR-3 (`(m-2)`-way shared ray `|v⟩`, `m >= 3`, generalizing R5 `Thm S2`):** `m -> 3` (CFS) gives `2(G^2)_{vv}/g_v + 2(G^3)_{vv}/g_v + Tr(G^2) <= 1` (`m=5`: 3-way; `m=6`: 4-way).
  - `I_3/3` fails (`11/9 > 1`); `rank(G) <= 2` fails (`1 + 4q^2 > 1`).
  - By Jensen (`(G^2)_{vv}/g_v >= g_v`, `(G^3)_{vv}/g_v >= g_v^2`, `Tr G^2 >= g_v^2 + (1-g_v)^2/2`), `7 x^2 + 2 x - 1 <= 0` pins **both** `λ_3(G)` **and** `g_v = ⟨v|G|v⟩` (for **any** unit `|v⟩`, **no eigenvector assumption!**) strictly below **`0.261203875`** (root in `(0.261203874, 0.261203875)`).
  - **Cor. SR-3a:** `3` mutually orthogonal `(m-2)`-way shared rays ⇒ `3 Tr(G^2) + 2 Tr(G^3) <= 1` (fails `11/9 > 1`) ⇒ **`W = ∅`**.
  - **Cor. SR-3b:** `2` orthogonal `(m-2)`-way shared rays `{e_0, e_2}` ⇒ `4 s^2 (4 s - 1) <= 0` (`s = (1-g_1)/2`) ⇒ **`g_1 >= 1/2`**.
- **Theorem SR-4 (NEW — 1-line `2×2` Cayley–Hamilton subspace-qubit exclusion, `m >= 4`):** Suppose `(m - 2)` settings share `|v⟩` (any positive weights) and the remaining `2` settings each contain **weight-1** `|w⟩` with `⟨v|w⟩ = 0` (`P := I_3 - |w⟩⟨w|`). Then **`W = ∅` in `ℂ^3`**! *(Simultaneously generalizes & strengthens R5 `Thm S3` for `m=4`, eliminates all `m=5` 3-way + disjoint weight-1 pair [including the star template `E57` bases `[0,1,2,4,5]` where `e_0` is shared on `E57` indices `(0,1,2)` and `e_1` on `(0,4,5)`], and eliminates all `m=6` 4-way + disjoint weight-1 pair!)*
  - *Proof (zero diagonality assumption on `G`):* Condition on `|v⟩` on the first `m-2` settings and on `P`-outcomes on the last `2`. Put `ρ_2 := G^{1/2} P G^{1/2} / g_P` (`rank(ρ_2) <= 2, Tr ρ_2 = 1`). Since `P|v⟩ = |v⟩`, `|ψ_v⟩ = G^{1/2}|v⟩/√g_v ∈ range(ρ_2)`. By the exact `2×2` Hermitian Cayley–Hamilton identity verified symbolically in `ℚ[p, c, d]`, **`2(ρ_2 + ρ_2^2) + (Tr(ρ_2^2) - 1) I_2 == 4 ρ_2^2`**. Thus conditional CFS gives `0 >= 4 ⟨ψ_v|ρ_2^2|ψ_v⟩ >= 4 ⟨ψ_v|ρ_2|ψ_v⟩^2 >= 4(g_v / g_P)^2 > 0`, forcing `g_v = 0`, contradicting `rank(G) = 3`.
- **Theorem SR-5 (`a`-way `|v⟩` + disjoint `(m-1-a)`-way `|w⟩`, `1 <= a <= m-2`):** `m -> 3` conditional modulus CFS gives `(|G_{vw}|^2 + 2|G_{vw}||(G^2)_{vw}|)/(g_v g_w) + (G^2)_{vv}/g_v + (G^2)_{ww}/g_w <= 1` (`m=5`: `(2,2)`; `m=6`: `(3,2), (4,1)`). At `G = I_3/3`: `2/3 + (5/3)|⟨v|w⟩|^2 <= 1 ⟺` **`|⟨v|w⟩|^2 <= 1/5`**. Thus `I_3/3` is **forbidden** whenever `|⟨v|w⟩|^2 > 1/5` (exact values at `E57` nonzero overlaps: `1/9 -> 23/27`, `1/6 -> 17/18` pass; `1/5 -> 1/1` tight; `1/4 -> 13/12`, `1/3 -> 11/9`, `4/9 -> 38/27`, `1/2 -> 3/2`, `2/3 -> 16/9`, `3/4 -> 23/12`, `7/9 -> 53/27` all fail `> 1`).
- **Theorem SR-6 (`m = 6` three disjoint pairs `(2,2,2)` on `(|v_0⟩,|v_1⟩,|v_2⟩)`):** Single-word `m -> 3` CFS constrains `(|G_{01}|^2/(g_0 g_1) + |G_{02}|^2/(g_0 g_2) + |G_{12}|^2/(g_1 g_2) + 2|G_{01}G_{12}G_{20}|/(g_0 g_1 g_2)) <= 1`, forbidding `I_3/3` whenever `(|v_0⟩,|v_1⟩,|v_2⟩)` violates 3-state CFS.
- **Theorem SR-7 (`(m-3)`-way shared ray `|v⟩`, `m >= 4` — `m=5` single pair; `m=6` 3-way):**
  - *`Thm C2` (`ℂ^3`, pinned R6):* `3((G^2)_{vv}/g_v) Tr(G^2) + 3(G^4)_{vv}/g_v <= 1` (`I_3/3` gives `4/9 <= 1`). General **non-eigenvector** pin `15 g_v^3 - 6 g_v^2 + 3 g_v <= 2` (`disc = -44 < 0`) ⇒ **`g_v < 0.514712793`** `(0.514712792, 0.514712793)`.
  - *`Q11_16_m4` (self-contained, all `ℂ^d`):* `48((G^2)_{vv}/g_v) Tr(G^2) + 33(G^4)_{vv}/g_v <= 16` ⇒ in `ℂ^3`, `105 g_v^3 - 48 g_v^2 + 24 g_v <= 16` ⇒ **`g_v < 0.547743766`** `(0.547743765, 0.547743766)`; in all `ℂ^d`, `81 g_v^3 <= 16` ⇒ **`g_v < 0.582386977`** `(0.582386976, 0.582386977)`.
  - **Cor. SR-7a (`3` mutually orthogonal `(m-3)`-way shared rays):** Summing weighted by `g_i` recovers exact `4×B` **`3(Tr G^2)^2 + 3 Tr(G^4) <= 1`** (`Thm C2` ⇒ **`λ_1 < 0.604458745`**, **`λ_3 > 0.029619756`**, **`Tr G^2 < 0.471696239`**; self-contained `Q_{11/16}` ⇒ `λ_1 < 0.634531149`, `λ_3 > 0.001946468`)!
  - **Cor. SR-7b (Subspace-qubit `I_3/3` exclusion: `(m-3)`-way `|v⟩` + disjoint `3`-way weight-1 `|w⟩`, `⟨v|w⟩ = 0`, all `m >= 4` — e.g. `m=6` `E57 [1,2,3,4,5,6]`):** Using exact identity `(p^2+q^2)-(x^2+(1-x)^2) == 2(x-q)(p-x) >= 0` (`y := g_v/(1-g_w)`):
    - *`Thm C2` (all `m >= 4`):* `9 y^3 - 6 y^2 + 3 y <= 1` ⇒ **`I_3/3` forbidden (`9/8 > 1`)**, **`y < 0.464215594`** `(0.464215593, 0.464215594)`. Specifically for **`m = 6`** (where swapping `|v⟩ ↔ |w⟩` also yields a `4`-tuple; note `m = 4, 5` already have `W = ∅` via `SR-1`/`SR-4`, while for `m >= 7` swapping yields an `(m - 2) >= 5`-tuple and is not claimed), if both `|v⟩` and `|w⟩` are weight-1, then **`g_1 > 0.365919068`** (`> 1/3`, where `|e_1⟩ ⊥ |v⟩, |w⟩`).
    - *`Q11_16_m4` (self-contained, all `m >= 4`):* `129 y^3 - 96 y^2 + 48 y <= 16` ⇒ **`I_3/3` forbidden (`129/128 > 1`)**, **`y < 0.497422658`** `(0.497422657, 0.497422658)`. Specifically for **`m = 6`**, if both `|v⟩` and `|w⟩` are weight-1, then **`g_1 > 0.335628247`** (`> 1/3`).
- **Theorem SR-8 (`m = 6` two disjoint pairs `(2, 2)` on `(|v⟩, |w⟩)`):** `(|G_{vw}|^2 Tr(G^2) + |(G^2)_{vw}|^2 + 2|G_{vw}||(G^3)_{vw}|)/(g_v g_w) + 2((G^2)_{vv}/g_v)((G^2)_{ww}/g_w) <= 1` (at `I_3/3`: `2/9 + (2/3)|⟨v|w⟩|^2 <= 8/9 < 1`, consistent with live shared-pair extensions).

---

## 5. Exact Live & Excluded Positive Controls (`exact`, `ℤ` and `ℤ[√-3]`)

`verify_m56_bounds.py` Sec 5 rebuilds `E57` (`57` rays, `22` ONBs, `9` distinct nonzero rational overlaps `{1/9, 1/6, 1/4, 1/3, 4/9, 1/2, 2/3, 3/4, 7/9}`) and the `12` four-outcome Titov Hesse POVMs (verifying exact completeness `∑ F = I_3`) over `ℤ[√-3]`, plus pins `followup/real-analogue-game.json` (`5,904 B`, `8453707e...`, verifying exact completeness of all `5` Alice and `11` Bob rational POVMs) and `round7/fourier7/certs/cert_fourier7_allstate.json.gz` (`116,639 B`, `500b204b...`):

- **9 Live exact `G = I_3/3` word-coverage controls (`0` uncovered words each):**
  1. `hesse_4x12` (`E57 [0,10,12,14]`, `m=4`, `81/81` vs `12` Titov POVMs, `0` shared rays)
  2. **`hesse_plus_B1_m5_shared`** (`E57 [0,1,10,12,14]`, `m=5`, `243/243`, shared `[(0, 2)]` — live `m=5` `SR-7` control!)
  3. **`hesse_plus_B1_B2_m6_3way`** (`E57 [0,1,2,10,12,14]`, `m=6`, `729/729`, shared `[(0, 3)]` — live `m=6` 3-way `SR-7` control!)
  4. **`hesse_plus_B1_B4_m6_star`** (`E57 [0,1,4,10,12,14]`, `m=6`, `729/729`, shared `[(0, 2), (1, 2)]`)
  5. `cabello_5x9` (`E57 [0,10,13,18,21]`, `m=5`, `243/243` vs `B[1..9]`, `0` shared rays)
  6. **`cabello5_plus_B1_m6_shared`** (`E57 [0,1,10,13,18,21]`, `m=6`, `729/729` vs `B[1..9]`, shared `[(0, 2)]`)
  7. **`cabello_9x5_m9_3x3way`** (`E57 [1..9]`, `m=9`, `19,683/19,683` vs `cab5`, shared `[(0, 3), (1, 3), (2, 3)]`)
  8. `real_5x11` (`m=5`, `243/243` vs `11` pure-`ℚ` Bob POVMs, `0` shared rays)
  9. **`real5_plus_Bshared_m6`** (`m=6`, `729/729` vs `11` Bob POVMs, shared `[(1,0,0), 2]`)
- **Zero-shared-ray structural checks:** `E57 [10,11,12,14,16,19]` (`m=6`) and `F7 [0,10..15]` (`m=7`).
- **4 Excluded `E57` shared-ray templates:** `[0,1,2,3,10]` (`m=5`, `[(0,4)]` ⇒ `SR-1` `W=∅`), `[0,1,2,4,5]` (`m=5`, `[(0,3),(1,3)]` ⇒ `SR-4` `W=∅`), `[0,1,2,3,4,5]` (`m=6`, `[(0,4),(1,3)]` ⇒ `SR-4` `W=∅`), `[1,2,3,4,5,6]` (`m=6`, `[(0,3),(1,3)]` ⇒ `SR-7b` `I_3/3 ∉ W` + `SR-2` `G_{01}=0`).
- **`ℂ^4` `SR-1` sharpness control:** `G = diag(1/3, 1/3, 1/3, 0)` with Hesse MUBs `⊕ |e_3⟩`.

---

## 6. Dual Independent Verification, Negative Controls, and Manifest

1. **Primary verifier ([verify_m56_bounds.py](verify_m56_bounds.py)):** Pure Python 3.9 stdlib (AST-checked, zero repo imports, zero floats in proof steps), exact fraction-free **Bareiss Sylvester minors** (`150/150` blocks), strict collection manifest pinning all 9 SOS specs `(m, degree, rhs, w_sp2, w_c4)` and all 11 Farkas barrier specs, pivoted `Fraction` PSD check (`72` POVMs), direct cycle-enumeration Farkas features, exact `ℚ[vars]` identities, `E57`/`Real 5×11` coverage, and **`42/42` hostile negative controls** (`~3.2 s`).
2. **Independent secondary verifier ([independent_verify_m56_ldl.py](independent_verify_m56_ldl.py)):** Zero shared code, pure Python 3.9 stdlib, exact `Fraction` **unpivoted symmetric `LDL^T` with full `L D L^T == M` reconstruction** (`150/150` blocks), strict collection manifest & `rays`/`povm` length/type/mask guards pinning all 9 SOS specs and all 11 Farkas specs, exhaustive `m!`-permutation orbit canonicalizer for `m=4,5` and 3-round Weisfeiler–Leman refinement for `m=6`, exhaustive **7-principal-minor `3×3` PSD** check + **matrix-power trace (`Tr A^2..A^5`)** Farkas features (`11/11` barriers, `72` witnesses), and **`15/15` independent negative controls** (`~8.0 s`).
3. **Runtime & hygiene guards (`verify_all.sh`):** Rejects `-O` and `PYTHONOPTIMIZE=1` on both verifiers (`4/4` checks), rejects duplicate JSON keys / float literals / `NaN` / `Infinity` / `-Infinity`, enforces strict `type(x) is int`, confirms deterministic equality with `results/m56_exact_summary_r8.json`, verifies `SHA256SUMS`, and confirms zero `__pycache__`/`.pyc`/`.pyo`/`.so`/`.dylib`/`.tmp` artifacts.

### Artifact Manifest (`round8/m56_bounds/`)
- `verify_m56_bounds.py` — Standalone primary exact verifier (Bareiss, Secs 1–6, 42 neg ctrls)
- `independent_verify_m56_ldl.py` — Standalone independent exact verifier (`Fraction` `LDL^T`, 7-minor PSD, trace eval, 15 neg ctrls)
- `build_m56_sos_certs.py` — Offline builder for `certs/cert_m56_sos_exact.json.gz` (non-trusted; uses Clarabel)
- `build_farkas_and_audit.py` — Offline builder for `certs/cert_farkas_barriers_q.json.gz` and `results/m56_bfgs_audit_r8.json` (non-trusted; uses HiGHS/SciPy)
- `certs/cert_m56_sos_exact.json.gz` — `61,296 B`, 9 exact zero-slack all-`ℂ^d` SOS certificates (`150` SPD blocks)
- `certs/cert_farkas_barriers_q.json.gz` — `7,317 B`, 11 exact `ℚ^3` Pythagorean-ray Farkas no-go barriers (`72` witnesses)
- `results/m56_exact_summary_r8.json` — Deterministic `exact` summary receipt (regenerated & diff-checked in `verify_all.sh`)
- `results/m56_bfgs_audit_r8.json` — `3,489 B`, seed-logged (`seed = 20260808`) `numerical` BFGS audit receipt
- `verify_all.sh` — One-command sandboxed replay script
- `SHA256SUMS` — SHA-256 manifest of all deliverable files
- `REPORT.md` — This report
