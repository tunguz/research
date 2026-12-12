# PC-1816 Round 10 Line 4 — Pattern-Free Zero-Iff-Game Search & Rediscovery Gate (`round10/pattern_free/`)

**Scope & Standing Baselines:** All deliverables live exclusively under `round10/pattern_free/`. All frozen prior baselines (`followup/`, `round2/`–`round9/`, `review/`, `nonmax/results/cegar_*.json`, `HANDOFF.md`, `RESULTS.md`) are untouched (`699/699` prior SHA-256 entries intact). Global PC-1816 minimum remains **OPEN** (current record: Cabello complex `5×9 = 45` [`literature`]; best all-real in repo: `Peres-33 7×7 = 49` [`exact`]; no `< 45` game was found).

**Executive Verdict (Rediscovery Gate FAILED — Stop Criterion Triggered):**
1. **Exact zero-iff-game loss theory & controls (`exact`):** We prove exact zero-iff-game equivalence (`Thm Z1`), exact minimax operational identity & bi-Lipschitz equivalence for the scale-invariant harmonic-power-harmonic loss `L_harm` (`Thm Z2`), uniform convergence of smooth log-sum-exp annealing `L_LSE(·; τ) → L_minmax` (`Thm Z3`), and the exact **Collapsed-Basis Symmetry Trap** (`Thm Z4`). All four theorems are verified in pure zero-float exact arithmetic over `ℚ(√−3)` and the ordered field `ℚ(√2)` across **4 positive game controls** (`Cabello 5×9`, `F7 7×7`, `Peres-33 7×7`, `Titov 4×12`, including reversed Bob-word checks on both `7×7` games) and **10 exact non-game counterexamples** (`certs/exact_controls_r10.json`, `36/36` built-in hostile negative controls rejected in `verify_pattern_free_r10.py`).
2. **Mandatory Rediscovery Gate (`negative search` — `0 / 3` benchmarks passed):** Across **43** configurations spanning **11** distinct loss/optimizer architectures (exact-gradient C engine `pf_engine.c`, analytical gradients verified against central finite differences to `1.74 × 10⁻⁸` across all `108` loss/state/POVM combinations) and **`3,384`** unaided random starts (no zero pattern supplied, no library seeds):
   - **`4×12`** (Titov benchmark): **`0 / 1,424`** rediscovered (`hits_1e9 = hits_1e6 = hits_1e3 = 0`; `best L_minmax_sum = 0.01949`, `best L_minmax_max = 0.00236`).
   - **`5×9`** (Cabello benchmark): **`0 / 1,504`** rediscovered (`hits_1e9 = hits_1e6 = hits_1e3 = 0`; `best L_minmax_sum = 0.01756`, `best L_minmax_max = 0.00244`).
   - **`7×7`** (F7 & Peres-33 benchmarks, real & complex): **`0 / 456`** rediscovered (`hits_1e9 = hits_1e6 = hits_1e3 = 0`; `best L_minmax_sum = 0.02662`, `best L_minmax_max = 0.00250`).
3. **Mechanistic Diagnosis (`numerical` + `exact`):** Basin-of-attraction and curvature diagnostics (`results/basin_diagnostics_r10.json`, `results/extra_diagnostics_r10.json`) pinpoint **why** blind pattern-free continuous optimization fails despite having wide locally quadratic basins (`20/20` local recovery out to Frobenius perturbation `ε = 0.50` per basis on `Cabello 5×9`, `F7 7×7`, and `Titov 4×12`, and `ε = 0.15` on `Peres-33 7×7`):
   - **Exact Collapsed-Basis Symmetry Trap (`exact`, `Thm Z4`):** Under additive word losses `∑_f W_f`, collapsing all `m` Alice bases to `I₃` kills `3^m − 3` out of `3^m` words using a single Bob basis `B_0 = I₃`, achieving `L_minmax_sum = 1/3` (`3`-outcome Bob) or `1/4` (`4`-outcome Bob) — strictly *lower* than dropping a single Bob setting from `Cabello 5×9` (`4/9`), `Titov 4×12` (`2/3`), or `F7 7×7` (`14/3`).
   - **Strict positive local minima via coupled Alice–Bob combinatorial lock-in (`numerical`):** Smooth minimax (`AGG_SMAX`, `m8`) and anti-collapse annealing (`m9`, `m10`) completely escape the collapsed-basis trap and boost **single-party** random recovery dramatically when the partner is held exact (`Titov 4×12` Alice recovery jumps from `1/24 = 4.2%` to **`18/32 = 56.3%`**, reaching `1.55 × 10⁻²⁹`; `Titov 4×12` Bob jumps `1/24 → 3/32 = 9.4%`; `Cabello 5×9` Alice jumps `0/24 → 3/32 = 9.4%`). Yet when **both** parties start randomly, mutual co-adaptation locks Alice and Bob into **strict positive local minima** verified to `‖∇L‖ ≤ 3.75 × 10⁻⁹` with **`0 / 200` descent directions and `0 / 200` negative-curvature directions** across all three benchmarks (directional curvatures strictly in `[+4.48 × 10⁻³, +4.44 × 10⁻²]`).
   - **Polynomial gradient underflow (`numerical`):** Raw algebraic `L_poly(P)` averages `10⁻³⁸.⁷⁷` (`4×12`), `10⁻³³.⁶²` (`5×9`), and `10⁻³⁷.⁸⁵` (`7×7`), confirming why direct optimization of raw `L_poly` suffers catastrophic underflow.
4. **Controlled Diagnostic Scan on `5×8` & `6×7` (`negative search`):** For completeness, we ran **`1,612`** blind random starts across **21** configurations on `5×8` (`996` starts, `0` hits; `best L_minmax_sum = 0.01994`, `best L_minmax_max = 0.00265`) and `6×7` (`616` starts, `0` hits; `best L_minmax_sum = 0.02048`, `best L_minmax_max = 0.00113`), covering `|Φ₃⟩` and free `|ψ⟩`, `3`-ONB, `3×4`-POVM, and `4×4`-POVM parametrizations.
5. **Decision per Validation Gate Criterion:** Because unconstrained continuous pattern-free optimization from random starts **failed all `3/3` known-game rediscovery benchmarks (`0/3,384`)**, it **fails the validation gate and should stop**. In particular, the `0/1,612` null scan on `5×8` and `6×7` provides **no calibrated statistical evidence against existence** — it simply reproduces the same `~0.02` positive local-minimum floor observed on known-solvable `4×12`, `5×9`, and `7×7`.

---

## 1. Exact Zero-Iff-Game Loss Theory (`exact`)

Let `|X| = m`, `|Y| = n`, Alice outcome alphabets `[k_A(x)]`, Bob outcome alphabets `[k_B(y)]`, and let `F := ∏_{x ∈ X} [k_A(x)]` be the set of Alice deterministic words (`|F| = ∏_x k_A(x)`). Given any bipartite quantum strategy `(ρ, {E_{x,a}}, {F_{y,b}})` with `ρ ⪰ 0`, `Tr ρ = 1`, `E_{x,a} ⪰ 0`, `∑_a E_{x,a} = I`, `F_{y,b} ⪰ 0`, `∑_b F_{y,b} = I`, define the probability table
$$P(a, b \mid x, y) := \operatorname{Tr}\!\bigl(\rho (E_{x,a} \otimes F_{y,b})\bigr) \ge 0, \qquad \sum_{a, b} P(a, b \mid x, y) = 1.$$
Define the canonical support predicate `V(a, b | x, y) := 1[P(a, b | x, y) > 0]`. By construction, the quantum winning probability on `V` is identically `P_win^Q(V) = 1`. Conversely, any game `V'` won perfectly by `P` satisfies `supp(P) ⊆ V'`, so `V = supp(P)` is the *hardest* game (strictly fewest surviving classical strategies) won perfectly by `P`. Therefore `P` realizes *some* perfect quantum zero-error game with zero perfect deterministic classical strategies **if and only if** `V = supp(P)` admits no deterministic classical strategy `(f, g) ∈ F × ∏_y [k_B(y)]` with `P(f(x), g(y) | x, y) > 0` for all `(x, y) ∈ X × Y`.

### Theorem Z1 (Exact Zero-Iff-Game Equivalence) (`exact`)
For any non-negative array `P(a, b | x, y) ≥ 0` and any strictly positive parameters `q_x > 0`, `r_b ≥ 1`, `q_y > 0`, and positive word weights `c_f > 0` (`f ∈ F`), define:
1. **Piecewise-linear exact losses:**
   $$W_f^{\mathrm{mm}}(P) := \min_{y \in Y} \max_{b \in [k_B(y)]} \min_{x \in X} P(f(x), b \mid x, y), \qquad L_{\mathrm{minmax}}(P) := \sum_{f \in F} W_f^{\mathrm{mm}}(P), \qquad L_{\mathrm{minmax,max}}(P) := \max_{f \in F} W_f^{\mathrm{mm}}(P).$$
2. **Exact algebraic polynomial loss (`C^∞` everywhere):**
   $$L_{\mathrm{poly}}(P) := \sum_{f \in F} \prod_{y \in Y} \left(\sum_{b \in [k_B(y)]} \prod_{x \in X} P(f(x), b \mid x, y)\right).$$
3. **Scale-invariant geometric-mean loss:**
   $$L_{\mathrm{geom}}(P) := \sum_{f \in F} \left(\prod_{y \in Y} \left[\frac{1}{k_B(y)} \sum_{b \in [k_B(y)]} \left(\prod_{x \in X} P(f(x), b \mid x, y)\right)^{1/m}\right]\right)^{1/n}.$$
4. **Scale-invariant Harmonic–Power–Harmonic loss (`C^∞` on `P > 0`, locally quadratic at non-degenerate zeros):**
   Using the negative power mean `H_{-q}(u_1, …, u_k) := \bigl(\frac{1}{k}\sum_{i=1}^k u_i^{-q}\bigr)^{-1/q}` (extended continuously by `0` whenever `min_i u_i = 0`) and `S_r(v_1, …, v_k) := \bigl(\frac{1}{k}\sum_{b=1}^k v_b^r\bigr)^{1/r}`,
   $$W_f^{\mathrm{harm}}(P) := H_{-q_y}^{(y)} \circ S_{r_b}^{(b)} \circ H_{-q_x}^{(x)}\bigl(P(f(x), b \mid x, y)\bigr), \qquad L_{\mathrm{harm}}(P; c) := \sum_{f \in F} c_f\, W_f^{\mathrm{harm}}(P).$$

Then all five losses are non-negative everywhere and have the **exact same zero set**:
$$L_{\mathrm{minmax}}(P) = 0 \iff L_{\mathrm{minmax,max}}(P) = 0 \iff L_{\mathrm{poly}}(P) = 0 \iff L_{\mathrm{geom}}(P) = 0 \iff L_{\mathrm{harm}}(P; c) = 0 \iff \text{supp}(P) \text{ has no perfect deterministic classical strategy}.$$

**Proof.** Every operator at level `x` (`min_x`, `∏_x`, `(∏_x)^{1/m}`, `H_{-q_x}`) maps `ℝ_{≥0}^m → ℝ_{≥0}` and vanishes **iff** `∃x ∈ X: P(f(x), b | x, y) = 0`. Every operator at level `b` (`max_b`, `∑_b`, `S_{r_b}`) maps `ℝ_{≥0}^{k_B(y)} → ℝ_{≥0}` and vanishes **iff** every `b`-entry vanishes, i.e., `∀b ∈ [k_B(y)] ∃x ∈ X: P(f(x), b | x, y) = 0` (setting `y` excludes word `f`). Every operator at level `y` (`min_y`, `∏_y`, `(∏_y)^{1/n}`, `H_{-q_y}`) maps `ℝ_{≥0}^n → ℝ_{≥0}` and vanishes **iff** `∃y ∈ Y` excluding word `f`. Finally, summing (with `c_f > 0`) or maximizing non-negative terms over `f ∈ F` vanishes **iff** every `f ∈ F` is excluded by some `y ∈ Y`, which is the exact negation of `∃f ∈ F ∀y ∈ Y ∃b ∈ [k_B(y)] ∀x ∈ X: P(f(x), b | x, y) > 0` (existence of a winning deterministic classical strategy `(f, g)`). `□`

### Theorem Z2 (Exact Minimax Operational Identity & Bi-Lipschitz Sandwich) (`exact`)
For every `P ≥ 0`, `q_x > 0`, `r_b ≥ 1`, `q_y > 0`, and `k_{B,\max} := \max_y k_B(y)`:
1. **Minimax operational identity:**
   $$L_{\mathrm{minmax,max}}(P) = \max_{f \in F,\; g \in \prod_y [k_B(y)]} \min_{(x, y) \in X \times Y} P(f(x), g(y) \mid x, y).$$
2. **Uniform bi-Lipschitz equivalence (unweighted `c_f ≡ 1`):**
   $$k_{B,\max}^{-1/r_b}\, L_{\mathrm{minmax}}(P) \;\le\; L_{\mathrm{harm}}(P; q_x, r_b, q_y) \;\le\; m^{1/q_x}\, n^{1/q_y}\, L_{\mathrm{minmax}}(P).$$
   In particular, `L_harm(P; q_x, r_b, q_y) → L_minmax(P)` uniformly as `q_x, r_b, q_y → ∞` with zero additive bias.

**Proof.**
(1) Fixing `f ∈ F`, for each `y ∈ Y` the inner choice `g(y) ∈ \arg\max_b \min_x P(f(x), b | x, y)` is independent across `y`, so `\max_{g} \min_{y} \min_{x} P(f(x), g(y) | x, y) = \min_{y} \max_{b} \min_{x} P(f(x), b | x, y) = W_f^{\mathrm{mm}}(P)`. Taking `\max_f` yields (1).
(2) For any `u ∈ ℝ_{≥0}^k` and `q > 0`, `k^{-1} u_{\min}^{-q} ≤ k^{-1} ∑_i u_i^{-q} ≤ u_{\min}^{-q}` gives `u_{\min} ≤ H_{-q}(u) ≤ k^{1/q} u_{\min}` (also holding at `u_{\min} = 0`). For `v ∈ ℝ_{≥0}^k` and `r ≥ 1`, `k^{-1} v_{\max}^r ≤ k^{-1} ∑_b v_b^r ≤ v_{\max}^r` gives `k^{-1/r} v_{\max} ≤ S_r(v) ≤ v_{\max}`. Since `H_{-q_y}`, `S_{r_b}`, and `H_{-q_x}` are all coordinatewise non-decreasing and positively 1-homogeneous, composing the three bounds word-by-word yields `k_{B,\max}^{-1/r_b} W_f^{\mathrm{mm}}(P) ≤ W_f^{\mathrm{harm}}(P) ≤ m^{1/q_x} n^{1/q_y} W_f^{\mathrm{mm}}(P)`. Summing over `f ∈ F` gives (2). `□`

*(Smoothness note: when `P(a,b|x,y) = |⟨u_{x,a} | M | v_{y,b}⟩|^2`, at a unique zero `u_1 → 0` with `u_2,…,u_m > 0`, `∂H_{-q}/∂u_1 → m^{1/q}` is finite and strictly positive, so `W_f^{\mathrm{harm}}(P)` vanishes quadratically in the underlying amplitudes — unlike `L_geom`, whose derivative diverges as `P^{1/m - 1}`, and unlike `L_poly`, which underflows to `~10⁻³⁵`.)*

### Theorem Z3 (Uniform Convergence of Smooth Log-Sum-Exp Annealing) (`exact`)
For `τ > 0`, define `\operatorname{smin}_\tau(u_1,…,u_k) := -\tau \ln(\frac{1}{k}\sum_i e^{-u_i/\tau})` and `\operatorname{smax}_\tau^{\mathrm{avg}}(v_1,…,v_k) := \tau \ln(\frac{1}{k}\sum_b e^{v_b/\tau})`, and set
$$W_f^{\mathrm{LSE}}(P; \tau) := \operatorname{smin}_\tau^{(y)} \circ \operatorname{smax}_\tau^{(b,\mathrm{avg})} \circ \operatorname{smin}_\tau^{(x)}\bigl(P(f(x), b \mid x, y)\bigr), \qquad L_{\mathrm{LSE}}(P; \tau) := \sum_{f \in F} W_f^{\mathrm{LSE}}(P; \tau).$$
Then for every `P ≥ 0` and `τ > 0`, `L_LSE(P; τ) ≥ 0` and
$$-\tau \ln k_{B,\max} \;\le\; W_f^{\mathrm{LSE}}(P; \tau) - W_f^{\mathrm{mm}}(P) \;\le\; \tau \ln(m n),$$
so `lim_{τ → 0⁺} L_LSE(P; τ) = L_minmax(P)` uniformly, with limiting exact zero set equal to the zero-error game set.

**Proof.** For `u ≥ 0`, `\min u ≤ \operatorname{smin}_\tau(u) ≤ \min u + \tau \ln k` and `0 ≤ \max v - \tau \ln k ≤ \operatorname{smax}_\tau^{\mathrm{avg}}(v) ≤ \max v`, and both operators are monotone and shift-equivariant (`f(x + c) = f(x) + c`). Composing yields the two-sided uniform bound. `□`

### Theorem Z4 (Exact Collapsed-Basis Symmetry Trap) (`exact`)
At `|Φ₃⟩`, for any `m ≥ 2` and `n ≥ 2`, choose all `m` Alice ONBs equal to the computational basis `A_0 = … = A_{m-1} = I₃`, and choose Bob setting `B_0 = I₃` (or its 4-outcome splitting `{e_0, e_1, e_2/√2, e_2/√2}`) plus Bob settings `B_1, …, B_{n-1}` equal to the Fourier basis `F₃` (3-outcome) or the regular tetrahedron POVM `T_4 = {(1,±1,±1)/2}` (4-outcome). Then:
1. Setting `B_0` alone excludes **all `3^m − 3` non-constant Alice words**, leaving **exactly `3` uncovered words** `(0,…,0), (1,…,1), (2,…,2)`.
2. For 3-outcome `F₃` Bob settings, `L_minmax_sum = 3 × (1/9) = 1/3` and `L_minmax_max = 1/9` (and `L_harm(1,1,1) = 1/3`).
3. For 4-outcome `T_4` Bob settings, `L_minmax_sum = 3 × (1/12) = 1/4` and `L_minmax_max = 1/12` (and `L_harm(1,1,1) = 1/4`).

**Proof.** Any non-constant word `f ∈ {0,1,2}^m` contains at least two distinct indices `a ≠ a' ∈ {0,1,2}`. Every `e_b ∈ I₃` is orthogonal to at least one of `{e_a, e_{a'}}`, so `B_0` kills `f` (`W_f^{\mathrm{mm}} = 0`). On each constant word `(a,…,a)`, `B_0` gives `max_b P(a,b) = 1/3`, while `F₃` gives `P(a,b) = 1/9` for all `b ∈ {0,1,2}` and `T_4` gives `P(a,b) = 1/12` for all `b ∈ {0,1,2,3}`. Hence `W_{(a,…,a)}^{\mathrm{mm}} = 1/9` (3-outcome) or `1/12` (4-outcome), summing to `1/3` or `1/4` over `a ∈ {0,1,2}`. `□`

**Critical consequence:** Under additive losses `∑_f W_f`, the trivial collapsed-basis configuration achieves a **strictly lower** `L_minmax_sum` (`1/3` or `1/4`) than dropping a single Bob setting from the true world-record games (`Cabello 5×8`: `4/9`; `Titov 4×11`: `2/3`; `F7 7×6`: `14/3`), creating a massive degenerate attractor. Under minimax loss `L_minmax_max`, the ranking reverses (`Cabello 5×8`: `1/18 < 1/9`; `F7 7×6`: `1/18 < 1/12`; `Peres-33 7×6`: `1/6 − √2/9 ≈ 0.00953 < 1/12`).

---

## 2. Exact Verification on Positive & Negative Controls (`exact`)

All 14 controls below are serialized with zero floating-point literals in [`certs/exact_controls_r10.json`](certs/exact_controls_r10.json) (`49,228 B`) and independently verified from first principles (exact completeness `∑_b w_b |v_b⟩⟨v_b| = I₃`, exact Born normalization `∑_{a,b} P = 1`, exact `P_win^Q = 1`, pairwise distinctness of Alice/Bob settings for all positive games, Theorems Z1–Z2–Z4, plus reversed Bob-word checks on `F7 7×7` and `Peres-33 7×7`, and `36/36` hostile negative controls) by [`verify_pattern_free_r10.py`](verify_pattern_free_r10.py) on stock `/usr/bin/python3 -B`:

### 2.1 Exact Positive Controls (`4 / 4`, all `L_minmax = L_harm(1,1,1) = L_poly = 0`)
| Control Game | Field | Shape `(m × n)` | Bob Outcomes `k_B` | Forward Words (`uncov`) | Reversed Words (`uncov`) | Drop-1 Bob Uncovered Vector |
|---|---|---|---|---:|---:|---|
| `cabello_5x9` | `ℚ(√−3)` | `5 × 9` | `[3] × 9` | `243` (`0`) | — | `[8, 8, 8, 8, 8, 8, 8, 8, 8]` |
| `f7_7x7` | `ℚ(√−3)` | `7 × 7` | `[4] + [3] × 6` | `2,187` (`0`) | `2,916` (`0`) | `[84, 24, 24, 24, 24, 24, 24]` |
| `peres33_7x7` | `ℚ(√2)` | `7 × 7` | `[3] × 6 + [4]` | `2,187` (`0`) | `2,916` (`0`) | `[36, 36, 36, 36, 36, 36, 48]` |
| `titov_4x12` | `ℚ(√−3)` | `4 × 12` | `[4] × 12` | `81` (`0`) | — | `[6] × 12` |

### 2.2 Exact Negative / Non-Game Controls (`10 / 10`, all `L_minmax > 0, L_harm > 0, L_poly > 0`, exact Thm Z2 witness verified)
| Negative Control | Field / State | Uncovered / Total | Exact `L_minmax_sum` | Exact `L_minmax_max` | Exact `L_harm(1,1,1)` | Exact `L_poly > 0` |
|---|---|---:|---|---|---|:-:|
| `cabello_5x8_drop1` | `ℚ(√−3)` / `\|Φ₃⟩` | `8 / 243` | `4/9` | `1/18` | `160/459` | `True` |
| `f7_7x6_drop1_trine` | `ℚ(√−3)` / `\|Φ₃⟩` | `84 / 2,187` | `14/3` | `1/18` | `3,164/855` | `True` |
| `peres33_7x6_drop1_tet` | `ℚ(√2)` / `\|Φ₃⟩` | `48 / 2,187` | `5 − (10/3)√2` | `1/6 − (1/9)√2` | `15,895,088/18,681,855` | `True` |
| `titov_4x11_drop1` | `ℚ(√−3)` / `\|Φ₃⟩` | `6 / 81` | `2/3` | `1/9` | `11/59` | `True` |
| `cabello_5x9_product_00` | `ℚ(√−3)` / `\|00⟩` | `81 / 243` | `27/2` | `1/6` | `135/13` | `True` |
| `cabello_5x9_mixed_I9` | `ℚ(√−3)` / `I₉/9` | `243 / 243` | `27` | `1/9` | `27` | `True` |
| `cabello_5x9_rot_1e3` (`t=1/1000`) | `ℚ(√−3)` / `\|Φ₃⟩` | `54 / 243` | `131,976,076 / 9,000,018,000,009` | `8,000,000 / 9,000,018,000,009` | exact `ℚ` (`> 0`, `598`-digit) | `True` |
| `collapsed_trap_5x9` | `ℚ(√−3)` / `\|Φ₃⟩` | `3 / 243` | `1/3` | `1/9` | `1/3` | `True` |
| `collapsed_trap_7x7` | `ℚ(√−3)` / `\|Φ₃⟩` | `3 / 2,187` | `1/4` | `1/12` | `1/4` | `True` |
| `collapsed_trap_4x12` | `ℚ(√−3)` / `\|Φ₃⟩` | `3 / 81` | `1/4` | `1/12` | `1/4` | `True` |

*(Plus direct `Thm Z4` verification on `5×8` and `6×7` inside `verify_pattern_free_r10.py`: both give `3` uncovered words, `L_minmax_sum = 1/3`, `L_minmax_max = 1/9`.)*

---

## 3. Continuous Engine Architecture & Basin-of-Attraction Diagnostics (`numerical`)

### 3.1 Parametrizations, Gradients, and 11 Solver Architectures (`pf_engine.c`)
All numerical searches use a compiled C99 engine (`pf_engine.c`, compiled with `/usr/bin/clang -O3`, capped at `4` threads; all temporary binaries deleted prior to completion):
- **Chart-free polar whitening (`U(3)`, `O(3)`, `St(3, k)`, `St_ℝ(3, k)`):** Every measurement setting (`k ∈ {3, 4}`) is parameterized by an unconstrained matrix `Z ∈ ℂ^{3×k}` (or `ℝ^{3×k}`) mapped smoothly to `V = (Z Z^\dagger)^{-1/2} Z` via exact `3×3` Hermitian Jacobi eigendecomposition (`max recon err = 1.42 × 10⁻¹⁴` over 200 trials), guaranteeing exact POVM completeness `∑_b v_b v_b^\dagger = I₃` (`comp_err ≤ 4.4 × 10⁻¹⁶`) with zero chart singularities and periodic re-whitening. Exact analytical reverse-mode gradients use the Daleckii–Krein divided-difference formula `D_{ij} = -1/(s_i s_j (s_i + s_j))`.
- **State parametrizations:** Fixed `|Φ₃⟩` (`M = I₃/√3`), free Schmidt pure state `M = diag(s)/‖s‖₂`, and general `M ∈ ℂ^{3×3}/‖M‖_F`.
- **Self-test validation:** Analytical gradients match central finite differences to **`1.74 × 10⁻⁸`** max relative error across all `108` combinations (`real/complex × 3 state modes × {HARM, LSE, GEOM} × {SUM, POW, SMAX} × {fwd, sym_both}` with active anti-collapse hinge), and all 4 benchmark games evaluate to `L_minmax_sum ≤ 5.2 × 10⁻³⁰` (`uncov_1e12 = 0`, `1 − P_win^Q ≤ 5.2 × 10⁻³³`).
- **11 distinct loss/optimizer presets:**
  - `m0`: Annealed `L_harm` (`q_x, q_y: 0.5→8`, `r_b: 1→4`) + L-BFGS (`m=20`, Armijo).
  - `m1`: Annealed `L_LSE` (`τ: 0.08 → 1.5×10⁻⁴`) + sharp `L_harm` L-BFGS polish.
  - `m2`: Annealed `L_geom` (`ε: 10⁻² → 10⁻¹⁵`) + sharp `L_harm` L-BFGS polish.
  - `m3`: Cosine-decayed Adam (`700` steps) → annealed `L_harm` L-BFGS polish.
  - `m4`: Primal–dual multiplicative-weights word reweighting (`λ_f` updated on `Δ_F` with positive floor) + L-BFGS.
  - `m5`: Basin-hopping / Iterated Local Search (`12` hops with Metropolis tangent kicks `σ ∈ {0.25, 0.55}` and single-setting random reset moves).
  - `m6`: Alternating block-coordinate L-BFGS (Bob-only → Alice-only → joint) + annealing.
  - `m7`: Smooth `p`-norm word aggregation `AGG_POW` (`p: 2→3→5→8`) + L-BFGS.
  - `m8`: Pure smooth minimax `AGG_SMAX` (`β: 40 → 2,000`) + exact polish (repels collapsed-basis traps).
  - `m9`: Anti-collapse `Φ₄` hinge-annealed `L_harm` (`∑_{x<x'} max(0, Φ₄(U_x, U_{x'}) − 2.4)²`, vanishing strictly on all 4 benchmarks; `γ: 0.5→0.15→0.03→0.0`).
  - `m10`: Combined anti-collapse + `AGG_SMAX` + primal–dual word reweighting → exact unweighted polish (`γ = 0`).

### 3.2 Basin-of-Attraction & Local Landscape Diagnostics (`results/basin_diagnostics_r10.json`, `results/extra_diagnostics_r10.json`)
Perturbing every basis simultaneously by random Frobenius step `ε ∈ [0.005, 0.80]` (`20` trials per `ε`, `m0`), plus `24` trials holding one party exact and initializing the other completely randomly (`m0` vs `32` trials with `m8 + anti-collapse`), plus `32` random radial directions at `t = 0.01, 0.10`:

| Benchmark | Joint Basin `100%` (`20/20`) | Joint `ε = 0.20` | Joint `ε = 0.30` | Joint `ε = 0.50` | Joint `ε = 0.80` | Radial `L(0.10)/L(0.01)` | Bob-Rand (`m0` / `m8+anti`) | Alice-Rand (`m0` / `m8+anti`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `cabello_5x9` | `≤ 0.50` | `20/20` | `20/20` | `20/20` | `0/20` (`med=1/3`) | `97.79` | `0/24` / `0/32` | `0/24` / **`3/32` (`9.4%`)** |
| `f7_7x7` | `≤ 0.50` | `20/20` | `20/20` | `20/20` | `0/20` (`min_u9=135`) | `98.54` | `0/24` / — | `0/24` / — |
| `peres33_7x7_real` | `≤ 0.15` | `12/20` | `1/20` | `0/20` | `0/20` | `94.55` | `0/24` / — | `0/24` / — |
| `peres33_7x7_cpx` | `≤ 0.15` | `18/20` | `4/20` | `0/20` | `0/20` | `96.00` | `0/24` / — | `0/24` / — |
| `titov_4x12` | `≤ 0.50` | `20/20` | `20/20` | `20/20` | **`8/20`** (`med=1/4`) | `96.84` | `1/24` / **`3/32` (`9.4%`)** | `1/24` / **`18/32` (`56.3%`)** |

**Key diagnostic findings (`numerical`):**
1. **Quadratic local bowls:** Across all five benchmarks, `L(0.10)/L(0.01) ∈ [94.55, 98.54]` (vs `100` for an exact quadratic) and `dL/dt(0.01) ≈ 2 L(0.01)/0.01`. Inside the local basin, L-BFGS converges reliably to `L_minmax_sum ≤ 10⁻²¹` (`0` uncovered words).
2. **Sharp basin cliff & collapsed-basis medians:** Between `ε = 0.50` and `ε = 0.80`, joint recovery plunges from `100%` to `0%` on `Cabello 5×9` (median `= 0.333333 = 1/3`, `min_u9 = 3`) and `F7 7×7`, and drops to `40%` on `Titov 4×12` (median `= 0.2495 ≈ 1/4`). `Peres-33 7×7` has a narrower basin (`ε ≤ 0.15` for `100%`), slightly widened when embedded in `ℂ³` (`18/20` vs `12/20` at `ε = 0.20`).
3. **Single-party recovery vs coupled joint barrier (`extra_diagnostics_r10.json`):** Switching from `m0` (`AGG_SUM`) to `m8 + anti-collapse` boosts random-Alice recovery on `Titov 4×12` from `4.2%` (`1/24`) to **`56.3%` (`18/32`, down to `1.55 × 10⁻²⁹`)**, random-Bob on `Titov 4×12` to **`9.4%` (`3/32`, `8.00 × 10⁻²⁵`)**, and random-Alice on `Cabello 5×9` from `0%` to **`9.4%` (`3/32`, `1.23 × 10⁻²⁶`)**. Thus the solver works strongly when one party defines a fixed valid zero geometry — the failure mode in unaided joint search is **coupled Alice–Bob combinatorial lock-in**.
4. **Strict positive local minima (not saddles or under-convergence):** Extended `4×`-budget + `1,500`-step L-BFGS polish on random starts followed by `200`-direction finite-difference curvature probes (`h = 10⁻⁴`) confirmed **strict positive-definite bowls** at positive loss across all three benchmarks:
   - `4×12 (m8)`: `L_mm_sum = 0.02496`, `L_mm_max = 4.025 × 10⁻³`, `‖g‖ = 3.75 × 10⁻⁹`, **`0/200` descent**, **`0/200` negative curvature**, curvature `∈ [+4.48 × 10⁻³, +3.02 × 10⁻²]`.
   - `5×9 (m8)`: `L_mm_sum = 0.04443`, `L_mm_max = 5.905 × 10⁻³`, `‖g‖ = 9.51 × 10⁻¹⁰`, **`0/200` descent**, **`0/200` negative curvature**, curvature `∈ [+5.42 × 10⁻³, +3.08 × 10⁻²]`.
   - `7×7 real (m8)`: `L_mm_sum = 0.11694`, `L_mm_max = 1.169 × 10⁻²`, `‖g‖ = 1.35 × 10⁻⁹`, **`0/200` descent**, **`0/200` negative curvature**, curvature `∈ [+5.36 × 10⁻³, +4.44 × 10⁻²]`.
5. **Raw `L_poly` underflow:** Over 20 random starts each, average `log₁₀(L_poly)` is **`−38.77`** (`4×12`, max `2.58 × 10⁻³⁸`), **`−33.62`** (`5×9`, max `1.20 × 10⁻³¹`), and **`−37.85`** (`7×7`, max `1.01 × 10⁻³⁶`).

---

## 4. Mandatory Rediscovery Gate Results (`negative search`, `results/rediscovery_gate_r10.json`)

Every trial starts from an independent Haar-random initialization with **zero pattern supplied** and **no library seeds**. Strict success requires `uncov(10⁻⁹) = 0`, `1 − P_win^Q(10⁻⁹) < 10⁻¹²`, and `comp_err < 10⁻¹²`; loose hits at `10⁻⁶` and `10⁻³` are also logged (all `0`).

### 4.1 Benchmark Summary (`0 / 3` Passed, `0 / 3,384` Hits, `2,249.1 s` wall time on 4 cores)
| Benchmark | Configs | Random Starts | `hits_1e9` | `hits_1e6` | `hits_1e3` | Best `L_minmax_sum` | Best `L_minmax_max` | Min `uncov_1e9` | Wall Time (s) | Gate Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`4×12`** (Titov) | `13` | `1,424` | `0` | `0` | `0` | `0.019486` | `0.002364` | `3` | `276.8` | **FAIL** |
| **`5×9`** (Cabello) | `14` | `1,504` | `0` | `0` | `0` | `0.017560` | `0.002440` | `1` *(free `\|ψ⟩`)* | `496.1` | **FAIL** |
| **`7×7`** (F7 / Peres-33) | `16` | `456` | `0` | `0` | `0` | `0.026622` | `0.002502` | `3` | `1,476.3` | **FAIL** |
| **Total** | **`43`** | **`3,384`** | **`0`** | **`0`** | **`0`** | — | — | — | **`2,249.1`** | **FAIL (`0/3`)** |

### 4.2 Representative Per-Method Breakdown (Full 43-Row Log in `results/rediscovery_gate_r10.json`)
| Config Tag | Shape / Param | Method | Starts | `hits_1e9` | Best `L_mm_sum` | Best `L_mm_max` | Min `u_1e9` | End `‖g‖` |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `4x12_cpx_4povm_phi3_m0` | `4×12` `[3]^4×[4]^12` `\|Φ₃⟩` | `m0` HARM | `160` | `0` | `4.304e-2` | `6.755e-3` | `8` | `3.24e-5` |
| `4x12_cpx_4povm_phi3_m1` | `4×12` `[3]^4×[4]^12` `\|Φ₃⟩` | `m1` LSE | `100` | `0` | `9.308e-2` | `1.215e-2` | `3` | `6.43e-4` |
| `4x12_cpx_4povm_phi3_m2` | `4×12` `[3]^4×[4]^12` `\|Φ₃⟩` | `m2` GEOM | `100` | `0` | `9.210e-2` | `1.519e-2` | `3` | `8.52e-4` |
| `4x12_cpx_4povm_phi3_m3` | `4×12` `[3]^4×[4]^12` `\|Φ₃⟩` | `m3` Adam | `100` | `0` | `1.760e-1` | `8.334e-2` | `6` | `1.14e-4` |
| `4x12_cpx_4povm_phi3_m8` | `4×12` `[3]^4×[4]^12` `\|Φ₃⟩` | `m8` SMAX | `160` | `0` | `2.428e-2` | `3.689e-3` | `74` | `1.13e-6` |
| `4x12_cpx_4povm_free_m10` | `4×12` `[3]^4×[4]^12` free `\|ψ⟩` | `m10` Combo | `100` | `0` | `1.949e-2` | `2.364e-3` | `81` | `5.88e-6` |
| `5x9_cpx_phi3_m0_harm` | `5×9` `[3]^5×[3]^9` `\|Φ₃⟩` | `m0` HARM | `160` | `0` | `9.637e-2` | `2.140e-2` | `3` | `8.52e-5` |
| `5x9_cpx_phi3_m2_geom` | `5×9` `[3]^5×[3]^9` `\|Φ₃⟩` | `m2` GEOM | `100` | `0` | `1.000e+0` | `3.333e-1` | `3` | `6.66e-19` |
| `5x9_cpx_phi3_m4_rewt` | `5×9` `[3]^5×[3]^9` `\|Φ₃⟩` | `m4` Rewt | `100` | `0` | `2.573e-2` | `4.758e-3` | `243` | `1.69e-7` |
| `5x9_cpx_phi3_m8_smax` | `5×9` `[3]^5×[3]^9` `\|Φ₃⟩` | `m8` SMAX | `160` | `0` | `2.554e-2` | `2.973e-3` | `234` | `9.73e-8` |
| `5x9_cpx_phi3_m10_combo` | `5×9` `[3]^5×[3]^9` `\|Φ₃⟩` | `m10` Combo | `120` | `0` | `2.444e-2` | `4.871e-3` | `216` | `1.93e-8` |
| `5x9_cpx_free_m10_combo` | `5×9` `[3]^5×[3]^9` free `\|ψ⟩` | `m10` Combo | `80` | `0` | `1.756e-2` | `5.078e-3` | `243` | `3.78e-5` |
| `5x9_cpx_4povm_phi3_m10` | `5×9` `[3]^5×[4]^9` `\|Φ₃⟩` | `m10` Combo | `80` | `0` | `1.881e-2` | `2.440e-3` | `243` | `2.00e-6` |
| `7x7_real_mix_phi3_m10` | `7×7` real `[3]^7×([3]^6+[4])` | `m10` Combo | `32` | `0` | `3.104e-2` | `6.162e-3` | `1,215` | `2.24e-6` |
| `7x7_real_mix_sym_m8` | `7×7` real two-sided `L_{AB}+L_{BA}` | `m8` SMAX | `20` | `0` | `5.641e-2` | `8.389e-3` | `2,187` | `4.73e-9` |
| `7x7_cpx_mix_phi3_m10` | `7×7` cpx `[3]^7×([3]^6+[4])` | `m10` Combo | `32` | `0` | `3.914e-2` | `6.373e-3` | `891` | `7.19e-6` |
| `7x7_cpx_4povm_phi3_m10` | `7×7` cpx `[3]^7×[4]^7` `\|Φ₃⟩` | `m10` Combo | `24` | `0` | `2.662e-2` | `4.302e-3` | `1,701` | `7.90e-6` |
| `7x7_cpx_mix_free_m10` | `7×7` cpx `[3]^7×([3]^6+[4])` free `\|ψ⟩` | `m10` Combo | `24` | `0` | `2.781e-2` | `2.502e-3` | `864` | `2.22e-5` |

*(Note: On `5x9_cpx_free_m0_harm`, `min_u9 = 1` occurs when `m0` simultaneously collapses Alice bases and drives the free Schmidt state toward a product state `|00⟩`, leaving only the single constant word `(0,0,0,0,0)` uncovered — a free-state refinement of the `Thm Z4` symmetry trap with `best_mm_sum = 0.1938`.)*

---

## 5. Controlled Diagnostic Scan on `5×8` & `6×7` (`negative search`, `results/target_5x8_6x7_r10.json`)

Because the Rediscovery Gate failed (`0/3`), we executed a controlled diagnostic scan (`21` configs, `1,612` blind random starts, `1,198.3 s` wall time on 4 cores) on the two primary `< 45` targets `5×8` and `6×7` across `|Φ₃⟩` and free `|ψ⟩`, `3`-ONB, `3×4`-POVM, `4×4`-POVM, complex and real, and two-sided symmetric `6×7`:

| Target Shape | Configs | Random Starts | `hits_1e9` | `hits_1e6` | `hits_1e3` | Best `L_minmax_sum` | Best `L_minmax_max` | Min `uncov_1e9` | Wall Time (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`5×8`** (`3×3`, `3×4`, `4×4`; `\|Φ₃⟩` & free `\|ψ⟩`) | `11` | `996` | `0` | `0` | `0` | `0.019938` | `0.002650` | `3` | `487.6` |
| **`6×7`** (`3×3`, `3×4`, sym, real; `\|Φ₃⟩` & free `\|ψ⟩`) | `10` | `616` | `0` | `0` | `0` | `0.020477` | `0.001134` | `9` | `710.7` |
| **Total** | **`21`** | **`1,612`** | **`0`** | **`0`** | **`0`** | — | — | — | **`1,198.3`** |

Every single `5×8` and `6×7` trajectory converged to the exact same `~0.02–0.04` positive local-minimum floor (`‖g‖` down to `2.27 × 10⁻⁹` on `5x8_cpx_onb_phi3_m9` and `3.18 × 10⁻⁹` on `6x7_cpx_onb_sym_m8`) as the known-solvable `4×12`, `5×9`, and `7×7` benchmarks.

**Conclusion (`negative search` / Stop Decision):** Unconstrained continuous pattern-free optimization from random starts fails the mandatory rediscovery gate (`0/3` benchmarks, `0/3,384` starts) and **should stop**. Discovering new two-qutrit zero-error games (or certifying their absence) requires combinatorial/algebraic structure (skeletons, ray libraries, exact Farkas/SDP cuts, or symmetry-reduced families) rather than unguided continuous optimization over `(ψ, E, F)`.

---

## 6. Deliverables & Sandboxed Verification Manifest (`round10/pattern_free/`)

Replay command (stock macOS `/usr/bin/python3 -B`, Python 3.9.6, stdlib only, assertions enabled, zero compiled binaries):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/pattern_free && bash verify_all.sh
```

| File | Role | Label / Trust |
|---|---|---|
| `verify_all.sh` | Clean tree + binary check, `SHA256SUMS`, AST zero-float/stdlib check, `-O`/`PYTHONOPTIMIZE=1`/`--bogus` guards (`3/3`), exact verifier run | Orchestrator |
| `verify_pattern_free_r10.py` | Standalone stdlib zero-float verifier (`4` pos + `10` neg controls + `5` Thm Z4 traps + rev `7×7` + full 5-JSON reconciliation + `36/36` hostile controls) | **Trusted (`exact`)** |
| `certs/exact_controls_r10.json` | Exact zero-float algebraic controls over `ℚ(√−3)` and `ℚ(√2)` | Input cert (verified) |
| `build_exact_controls_r10.py` | Exact generator script for `certs/exact_controls_r10.json` | Generator (untrusted) |
| `pf_engine.c` | C99 multi-threaded continuous optimizer & diagnostic source (no binary retained) | Numerical engine |
| `results/basin_diagnostics_r10.json` | Full joint, single-party, and radial-profile basin logs across 5 benchmarks | Numerical receipt |
| `results/extra_diagnostics_r10.json` | `200`-dir curvature checks, `L_poly` underflow, and `m8+anti` single-party logs | Numerical receipt |
| `results/rediscovery_gate_r10.json` | Complete 43-config, `3,384`-start unaided rediscovery gate log | Negative-search receipt |
| `results/target_5x8_6x7_r10.json` | Complete 21-config, `1,612`-start `5×8` & `6×7` diagnostic scan log | Negative-search receipt |
| `results/summary_r10.json` | Reconciled master summary matching every number in `REPORT.md` verbatim | Reconciled receipt |
| `REPORT.md`, `SHA256SUMS` | This report & complete SHA-256 manifest | Docs / checksums |
