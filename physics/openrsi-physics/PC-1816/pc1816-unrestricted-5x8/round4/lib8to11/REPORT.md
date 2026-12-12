# PC-1816 · Round 4 · Fixed-Larger-Party Library Screen (`m = 8, 9, 10, 11`)

**Scope & goal.** Screen fixed-larger-party projective (and exact real `5×11` non-projective) configurations of size `m ∈ {8, 9, 10, 11}` outside Cabello's 92 already-certified `E57` extensions (`round3/`) against **arbitrary finite complex opposing POVMs**. Beating the current record product `5 × 9 = 45` (`literature`: Cabello) requires at most `T(m) = ⌊44/m⌋` opposing settings: **`T(8) = 5`**, **`T(9) = T(10) = T(11) = 4`**.

**Claim labels used throughout:**
- **`exact`** — pure integer / rational / algebraic-ring certificate verified by standalone Python 3.9 standard-library scripts with assertions enabled (no floats, no third-party dependencies).
- **`numerical`** — floating-point Clarabel SOCP / HiGHS LP computation (`float64`), explicitly noting fixed state (`G = I/3` vs sampled `G ∈ W`) and whether the full minimal-ray-set list or a subset was used.
- **`negative search`** — bounded heuristic / seed-selected sweep over a non-exhaustive subspace.
- **`literature`** — prior published result or earlier certified repository round (`round3/`, `followup/`, `review/`).

---

## Executive Summary

**Bottom line.** No two-qutrit Kochen–Specker / zero-error non-local game with question product `≤ 44` was found. The global minimum product for PC-1816 remains **open** (record: `5 × 9 = 45`).

1. **15 new standalone exact all-state certificates (`exact` — all pure/mixed states incl. rank-deficient marginals, all arbitrary finite complex opposing POVMs, zero Voronoi cuts on real certs):**
   - **Reversed exact real `5×11` game** ([`followup/real-analogue-game.json`](../../followup/real-analogue-game.json); 9 projective bases `REAL9` + 2 eight-outcome POVMs): **exact minimum `= 5`** over all states (`5`-basis upper bound verified on all `3⁹ · 8² = 1,259,712` full words; all-state disjoint 4-partition tree over `ℤ`, plus exact at-`I/3` 5-clique).
   - **`REAL9` (`[1,2,3,4,5,6,7,12,13]` in `real2`)**: **exact `min ≥ 6`** over all states, ruling out `9×4`, `9×5`, and by exact monotonicity all **`9/9` eight-basis subsets** (`min ≥ 6 > 5 = T(8)`).
   - **All `11/11` `O(3, ℤ)` orbits of `REAL9 + [b₁, b₂]` (`136/136` eleven-basis `real2` configs)**: **exact `min ≥ 5 > 4 = T(11)`** over all states (pure `ℤ`). By exact monotonicity, this also proves **`min ≥ 5`** for all **`17/17` `REAL9 + [b]`** (`m=10`, with `REAL9 + [0]` also directly certified) and **`6,273` additional `real2` `m = 9, 10` sub-configs** with `|C \ REAL9| ≤ 2`.
   - **All `9/9` eight-basis subsets of Cabello's nine in `E57`** (`[1..8]`, 1 `G432` orbit): **exact `min ≥ 6 > 5 = T(8)`** over all states via a **zero-branching 6-word pairwise-incompatible clique** over `ℤ[√-3]` plus one antiunitary swap involution (`G₁₁ ≥ G₂₂`), upgrading `review/README.md` §2.3 from `numerical` to `exact`.
   - **Combined exact count:** **`173` direct target-family configurations** (`1` non-proj `5×11` + `163` `real2` + `9` `E57 8of9`), or **`6,446` distinct configurations** including the `6,273` `real2` `m = 9, 10` monotonicity sub-configs (plus `2` non-proj `m = 10` subsets of reversed `5×11` by dropping one 8-outcome POVM). All 15 certificates are double-verified by independent Sylvester and `Fraction` `LDLᵀ` verifiers with **`217/217`** hostile/boundary negative controls rejected (`199` real + `18` E57).
   - **Bonus exact monotonicity corollary of `round3/` (`exact` via `literature`):** Because `round3/` certified all `92` `E57` supersets of `NINE = [1..9]` (`1` at `m=9`, `13` at `m=10`, `78` at `m=11`) have all-state `min = 5`, inclusion `B ⊂ B ∪ NINE` immediately implies all-state `min ≥ 5` for **`3,627` unrelated `E57` configs** (`117` `m=9` with `|B∩NINE|=8`, `2,808` `m=9` with `|B∩NINE|=7`, and `702` `m=10` with `|B∩NINE|=8`).
2. **100% exhaustive `E57` `m = 8, 9, 10, 11` screen at `G = I/3` (`numerical`, `0` unresolved):**
   - All **`6,874 / 6,874` `G432` orbits = `2,169,268 / 2,169,268` projective configurations** (`C(22,8) + C(22,9) + C(22,10) + C(22,11)`) closed against arbitrary opposing POVMs at `G = I/3`:
     - `m = 8`: `1,089 / 1,089` orbits (`319,770` configs) directly evaluated (`0` unresolved).
     - `m = 11`: `2,168 / 2,168` unrelated orbits (`705,354` configs) directly evaluated (`0` unresolved) + `4` `round3/` orbits (`78` configs).
     - `m = 9` (`1,599 / 1,599` = `497,420`) and `m = 10` (`2,014 / 2,014` = `646,646`): **100% closed (`0` uncovered)** by exact inclusion monotonicity from `m = 11`.
   - Exact `G432` orbit disjointness and size sums for `m = 8` and `m = 11` are independently verified in pure stdlib Python by [`reconcile_results.py`](reconcile_results.py).
3. **`real2` orbit screen at `G = I/3` (`numerical`, `0` unresolved):** `80 / 80` `O(3, ℤ)` orbits (`1,253` configs), including all `53` orbits (`1,080` configs) of `[0] + 8of9 + 2 outside` and `10` high-incidence Peres/CK/`ROT4` seeds.
4. **`u12` & `gauss2` screens at `G = I/3` (`numerical` / `negative search`, `0` unresolved):**
   - **Exhaustive `u12` extensions of Cabello's `NINE`** (`cab9 = [1,3,5,7,9,11,13,15,17]`): **`30 / 30` `Stab_{G1728}(cab9)` orbits** (`1,711` configs: `58` at `m=10`, `1,653` at `m=11`), all with `proj_lp = 4.0`, closed via integrality (`6` orbits, `61` cfgs) and direct 4-partition refutation (`24` orbits, `1,650` cfgs). Across the **4** `G1728`-conjugate copies of `cab9` in `u12` (`max overlap = 3`, `min union = 15 > 11`), this closes **`6,844` disjoint 10/11-basis extensions** (`232` at `m=10` + `6,612` at `m=11`, plus the `4` copies = `6,848`).
   - **Targeted seeds (`negative search`):** `75 / 75` `u12` seeds (`69` strictly `cab9`-free + `6` `u12_dualrev` organic rediscoveries of `cab9` and its extensions — the *only* `LP = 4.0` rows among the 75!) and `104 / 104` `gauss2` seeds closed (`0` unresolved).
5. **Non-maximal states & marginal regions `W` (`numerical`):** Verified `dead_at_I` (`I/3 ∉ W`) ≠ `W = ∅` on a concrete `E57 m = 8` orbit (`[1,3,5,7,10,11,14,16]`, where `W ≠ ∅` misses `I/3` yet yields a 6-clique), found a symmetric pure-Fourier `E57 m = 8` orbit (`[11,12,14,15,16,17,19,20]`) with exact-word `W = {I/3}` numerically, and refuted every verified non-maximal `G ∈ W` probe (`rev5x11`, `real2`, `E57`, `u12`).

---

## 1. Positive Controls (`results/positive_controls.json`)

| Control | Label | Full words | Min ray sets | Rays / lines | Result | Runtime |
|---|---|---:|---:|---:|---|---:|
| Cabello reversed 9 bases (`E57 [1..9]`) | `numerical` | `19,683` | `729` | `21 / 57` | `proj_cols = 13`, `LP = 4.0` (`farley_lb = 4.0`, `complete = True`), `k_proj = k_cg = 5`, CS `supp = 11`, `tight = 13`, `splits_into_4 = 0`; Cabello's 5 bases `[0,10,13,18,21]` cover all `729` minimal ray sets. | `0.172 s` |
| Reversed real `5×11` ([`followup/real-analogue-game.json`](../../followup/real-analogue-game.json)) | `exact` | `1,259,712` | `46,656` | `37 / 241` | `12` prefixes survive after 9 projective bases (`REAL9`), **`0`** survive after all 11 settings (`3⁹ · 8²`). Dropping any single Alice basis leaves `344` (`drop_0`) or `403` (`drop_1..4`) minimal ray sets uncovered. | `0.011 s` |

> **Structural clarification on `followup/real-analogue-game.json`:** Bob's 11 settings are **9 projective bases** (`REAL9 = [1,2,3,4,5,6,7,12,13]` in `real2`) **plus 2 eight-outcome non-projective POVMs** (containing integer coordinate `3`, outside `real2`), not 11 projective bases. We therefore certified and screened **both** the exact reversed `5×11` game (9 proj + 2 eight-outcome) and projective `real2` subsets/extensions of `REAL9`.

---

## 2. Exact All-State Certificates (`exact` — `certs/`, 15 files)

### 2.1 Mathematical soundness summary (`exact`)
- **Monotonicity:** If `A ⊆ B`, restricting any `B`-word to `A` shows any valid `K`-POVM cover against `A` at state `G` also excludes every word of `B` at the same `G`. Thus `min_cover(A, G) ≥ min_cover(B, G)` (with `+∞` when `G ∉ W`) for every `G ⪰ 0`, `Tr G = 1`.
- **Real-part reduction (for all 14 real certs):** When all fixed-party rays are real (`a ∈ ℤ³ \ {0}`), replacing any complex state marginal `G = ρ_Aᵀ ⪰ 0` (`Tr G = 1`, possibly rank-deficient) and arbitrary complex POVM blocks `F_{y,b} ⪰ 0` (`∑_b F_{y,b} = G`) by their entrywise real parts `G_R = (G + Gᵀ)/2` and `F_{y,b,R} = (F_{y,b} + F_{y,b}ᵀ)/2` preserves PSD-ness, the common sum `G_R`, `Tr G_R = 1` (hence `G_R ≠ 0`), and every orthogonality `a† F_{y,b} a = 0 ⇒ aᵀ F_{y,b,R} a = 0`. Spectral refinement reduces every setting to nonnegative real combinations of real special lines `a × b ∈ ℤ³` and 2×2 real symmetric PSD cones on single-ray planes `a⊥`.
- **Single-word cuts & strict PD pruning:** Every cut `L_j` satisfies `L_j|_{a⊥} ⪰ 0` for all `a ∈ w_j`, so `Tr(L_j G) ≥ 0`. Every prune tuple `(E₁, …, E_k)` has `H_r ∈ C(E_r)*` and strictly positive integer multipliers `c_j > 0` such that `M = −(∑ H_r + ∑ c_j L_j) ≻ 0` (checked both by exact Sylvester leading principal minors and independently by exact rational `LDLᵀ` pivots). Since `G ⪰ 0` and `Tr G = 1` (`G ≠ 0`), `Tr(M G) > 0` contradicts `Tr(M G) ≤ 0`.
- **Exact antiunitary swap for `E57 [1..8]`:** The antiunitary involution `g: (r₀, r₁, r₂) ↦ (r₀*, r₂*, r₁*)` preserves `idx = [1..8]` and sends `F_{y,b} ↦ P F_{y,b}* Pᵀ` (`P` swaps indices `1 ↔ 2`), mapping `G ↦ P Gᵀ Pᵀ` (preserving PSD-ness, trace 1, and all orthogonalities while swapping `G₁₁ ↔ G₂₂`). Hence WLOG `G₁₁ ≥ G₂₂`, i.e., `Tr(diag(0, 1, −1) G) ≥ 0`. All 15 pairs of the 6 clique words are refuted over `ℤ[√-3]` with `sym_coeff ≥ 0` and zero tree branching.

### 2.2 Certificate inventory (`exact`)

All 14 real certificates use pure single-word cuts (`0` Voronoi/symmetry cuts); `verify_real_exact.py` and `independent_real_check.py` enforce exact schema keys `{"K", "words", "cuts", "prunes", "tree"}` and reject any unexpected field.

| Certificate file | Family / Representative `idx` | Orbit size | Ring | Bound | `\|S\|` | Cuts | Prunes / Pairs | Tree nodes (`B/F/P`) | Size (bytes) | Primary (`s`) | Indep `LDLᵀ` (`s`) | Neg ctrls |
|---|---|---:|---|---|---:|---:|---:|---|---:|---:|---:|---:|
| [`cert_rev_real5x11.json`](certs/cert_rev_real5x11.json) | Reversed real `5×11` (9 proj + 2×8-POVM) | 1 | `ℤ` | **`= 5`** | 10 | 28 | 75 (+10) | `190` (`49/2/139`) | 23,231 | 0.023 | 0.125 | `17/17` |
| [`cert_real9_k5.json`](certs/cert_real9_k5.json) | `REAL9` `[1,2,3,4,5,6,7,12,13]` | 1 | `ℤ` | `≥ 6` | 14 | 16 | 74 | `101` (`22/0/79`) | 19,908 | 0.004 | 0.046 | `14/14` |
| [`cert_real9_plus0.json`](certs/cert_real9_plus0.json) | `REAL9 + [0]` | 1 | `ℤ` | `≥ 5` | 7 | 30 | 16 | `23` (`7/0/16`) | 8,353 | 0.002 | 0.023 | `14/14` |
| [`cert_real11_0_8.json`](certs/cert_real11_0_8.json) | `REAL9 + [0, 8]` | 12 | `ℤ` | `≥ 5` | 12 | 27 | 97 | `225` (`58/3/164`) | 21,219 | 0.004 | 0.064 | `14/14` |
| [`cert_real11_0_22.json`](certs/cert_real11_0_22.json) | `REAL9 + [0, 22]` | 4 | `ℤ` | `≥ 5` | 24 | 37 | 235 | `379` (`96/1/282`) | 54,787 | 0.009 | 0.183 | `14/14` |
| [`cert_real11_8_9.json`](certs/cert_real11_8_9.json) | `REAL9 + [8, 9]` | 6 | `ℤ` | `≥ 5` | 20 | 39 | 419 | `934` (`230/21/683`) | 93,098 | 0.014 | 0.275 | `14/14` |
| [`cert_real11_8_10.json`](certs/cert_real11_8_10.json) | `REAL9 + [8, 10]` | 12 | `ℤ` | `≥ 5` | 24 | 35 | 453 | `959` (`236/24/699`) | 101,872 | 0.015 | 0.327 | `14/14` |
| [`cert_real11_8_14.json`](certs/cert_real11_8_14.json) | `REAL9 + [8, 14]` | 12 | `ℤ` | `≥ 5` | 17 | 37 | 132 | `222` (`56/5/161`) | 31,142 | 0.006 | 0.113 | `14/14` |
| [`cert_real11_8_15.json`](certs/cert_real11_8_15.json) | `REAL9 + [8, 15]` | 24 | `ℤ` | `≥ 5` | 19 | 38 | 117 | `186` (`48/0/138`) | 26,566 | 0.006 | 0.097 | `14/14` |
| [`cert_real11_8_16.json`](certs/cert_real11_8_16.json) | `REAL9 + [8, 16]` | 12 | `ℤ` | `≥ 5` | 20 | 42 | 357 | `739` (`187/1/551`) | 79,752 | 0.013 | 0.262 | `14/14` |
| [`cert_real11_8_22.json`](certs/cert_real11_8_22.json) | `REAL9 + [8, 22]` | 24 | `ℤ` | `≥ 5` | 26 | 43 | 243 | `415` (`105/1/309`) | 61,222 | 0.011 | 0.247 | `14/14` |
| [`cert_real11_8_23.json`](certs/cert_real11_8_23.json) | `REAL9 + [8, 23]` | 12 | `ℤ` | `≥ 5` | 33 | 34 | 2,894 | `7,506` (`1825/217/5464`) | 676,919 | 0.092 | 2.083 | `14/14` |
| [`cert_real11_8_24.json`](certs/cert_real11_8_24.json) | `REAL9 + [8, 24]` | 12 | `ℤ` | `≥ 5` | 28 | 65 | 6,828 | `24,073` (`5831/769/17473`) | 1,872,921 | 0.255 | 5.539 | `14/14` |
| [`cert_real11_22_23.json`](certs/cert_real11_22_23.json) | `REAL9 + [22, 23]` | 6 | `ℤ` | `≥ 5` | 34 | 88 | 2,337 | `5,159` (`1259/136/3764`) | 583,530 | 0.081 | 1.821 | `14/14` |
| [`cert_e57_8of9_clique6.json`](certs/cert_e57_8of9_clique6.json) | `E57 [1..8]` (8-of-9 of Cabello) | 9 | `ℤ[√-3]` | `≥ 6` | 6 | 17 | 15 pairs | `0` (6-clique) | 5,980 | 0.891 | 0.271 | `18/18` |

*Note on `cert_rev_real5x11.json` at-`I/3` 5-clique:* The 10 pairwise integer witnesses `H_{ij} ∈ C(E_i ∩ E_j)*` have strictly negative exact traces `[-2, -6, -2, -3, -4, -2, -132, -2, -7, -86]`.

### 2.3 Exact monotonicity coverage breakdown (`exact`)

| Family | `m` | Relation | Configs | Exact all-state bound | Source |
|---|---:|---|---:|---|---|
| Reversed real `5×11` | 11 | 9 proj + 2 eight-outcome POVMs | `1` | `min = 5 > 4` | New (`cert_rev_real5x11.json`) |
| `REAL9_sub8` (`real2`) | 8 | `\|C ∩ REAL9\| = 8` | `9` | `min ≥ 6 > 5` | New (`cert_real9_k5.json` + monotonicity) |
| `REAL9` (`real2`) | 9 | `C = REAL9` | `1` | `min ≥ 6 > 4` | New (`cert_real9_k5.json`) |
| `REAL9 + 1` (`real2`) | 10 | `\|C ∩ REAL9\| = 9` (3 `O(3,ℤ)` orbits `[1,4,12]`) | `17` | `min ≥ 5 > 4` | New (`cert_real11_*` + monotonicity; `[0]` direct) |
| `REAL9 + 2` (`real2`) | 11 | `\|C ∩ REAL9\| = 9` (11 `O(3,ℤ)` orbits) | `136` | `min ≥ 5 > 4` | New (11 `cert_real11_*.json`) |
| `E57 8of9` (`E57`) | 8 | `\|C ∩ NINE\| = 8` (1 `G432` orbit) | `9` | `min ≥ 6 > 5` | New (`cert_e57_8of9_clique6.json`) |
| **Subtotal (direct target families)** | **8–11** | | **`173`** | **all `> T(m)`** | **15 new certs** |
| `real2` `8of9 + 1` | 9 | `\|C ∩ REAL9\| = 8, \|C \ REAL9\| = 1` | `153` | `min ≥ 5 > 4` | New (monotonicity from `REAL9+2`) |
| `real2` `7of9 + 2` | 9 | `\|C ∩ REAL9\| = 7, \|C \ REAL9\| = 2` | `4,896` | `min ≥ 5 > 4` | New (monotonicity from `REAL9+2`) |
| `real2` `8of9 + 2` | 10 | `\|C ∩ REAL9\| = 8, \|C \ REAL9\| = 2` | `1,224` | `min ≥ 5 > 4` | New (monotonicity from `REAL9+2`) |
| **Total newly implied (excl. 2 non-proj `m=10` subsets of rev `5×11`)** | **8–11** | | **`6,446`** | **all `> T(m)`** | **15 new certs** |
| `E57` `8of9 + 1`, `7of9 + 2`, `8of9 + 2` | 9–10 | `\|C ∪ NINE\| ≤ 11, C ⊉ NINE` | `3,627` | `min ≥ 5 > 4` | Corollary of `round3/` (92 `NINE`-supersets) |

---

## 3. Exhaustive `E57` Screen for `m = 8, 9, 10, 11` at `G = I/3` (`numerical`)

Because basis `0` (standard basis) is the unique basis of ray-degree signature `(4, 4, 4)` in `E57` (`57` rays, `22` bases), the monomial 6th-root unitary + complex-conjugation group `G432` (order `432`) is the full automorphism group of `E57`. Exact Burnside orbit counts (verified by full enumeration in `reconcile_results.py` for `m=8, 11` and `run_e57_m11_all.py` for `m=9, 10`):

| `m` | `T(m)` | Total configs `C(22,m)` | Total `G432` orbits | `round3/` exact (`NINE` supersets) | Unrelated orbits | `dead_at_I` | `excluded_clique` | `excluded_lb` | `excluded_4part_at_I` | Unresolved | Source / method |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 8 | 5 | `319,770` | `1,089` | `0` (`0`) | `1,089` (`319,770`) | `503` (`154,443`) | `68` (`18,441`, `lb=6.0`) | `518` (`146,886`, `min=5.014706`) | `0` | **`0`** | Direct (`e57_m8_final.jsonl`) |
| 9 | 4 | `497,420` | `1,599` | `1` (`1`) | `1,598` (`497,419`) | `72` (`24,660`) | `100` (`23,463`) | `306` (`101,244`) | `1,120` (`348,052`) | **`0`** | Exact monotonicity from `m=11` (`e57_monotonicity_final.json`) |
| 10 | 4 | `646,646` | `2,014` | `2` (`13`) | `2,012` (`646,633`) | `74` (`23,220`) | `82` (`22,194`) | `206` (`64,830`) | `1,650` (`536,389`) | **`0`** | Exact monotonicity from `m=11` (`e57_monotonicity_final.json`) |
| 11 | 4 | `705,432` | `2,172` | `4` (`78`) | `2,168` (`705,354`) | `46` (`13,284`) | `38` (`10,620`, `lb=5.0`) | `85` (`24,588`, `min=4.013841`) | `1,999` (`656,862`) | **`0`** | Direct (`e57_m11_final.jsonl`) |
| **Total** | | **`2,169,268`** | **`6,874`** | **`7` (`92`)** | **`6,867` (`2,169,176`)** | | | | | **`0`** | **100% closed at `G = I/3`** |

*Note on `m = 11` witness logging & Pass 1–3 progression:*
- Pass 1 reused `176` already-closed `m=11` orbits from structured runs and evaluated `1,992` orbits in `1,166.4 s` (`1,461 excluded_4part_at_I`, `83 excluded_lb`, `45 dead_at_I`, `38 excluded_clique`, `541 unresolved`).
- Pass 2 resolved `540 / 541` remaining orbits in `1,105.7 s` (`537 excluded_4part_at_I`, `2 excluded_lb`, `1 dead_at_I`), leaving **1** orbit `[3,4,10,11,12,13,14,15,16,17,19]` (size `432`).
- Pass 3 (`resolve_last_m11.py`, `results/e57_m11_pass3.json`) closed `[3,4,10,11,12,13,14,15,16,17,19]` on attempt 1 in `32.36 s` (`excluded_4part_at_I`, `n_S = 43`, `nodes = 15,660`).
- Every single one of the `1,999` `excluded_4part_at_I` rows in [`results/e57_m11_final.jsonl`](results/e57_m11_final.jsonl) stores its exact finite witness word set `S_words` (`n_S ∈ [7, 52]`, `max nodes = 18,279`); all `38` `excluded_clique` rows store `clique_words` (`len ≥ 5`); all `46` `dead_at_I` rows store `dead_word`.
- *Why `min_lb` is just above `T(m)`:* Column generation stopped early as soon as the valid Farley lower bound exceeded `T(m) + 0.02` (`5.02` for `m=8`, `4.02` for `m=11`, or `> T(m) + 1e-4` on timeout); these numbers are **lower bounds**, not tight LP values.
- *Corroborating direct `m = 9..11` structured sweep ([`results/e57_m9to11_kpart.jsonl`](results/e57_m9to11_kpart.jsonl)):* Independently tested `327` unrelated `G432` orbits (`62,288` configs across `8of9`, `0_7of9`, `7of9_no0`, `0_6of9`, `four_only`, and orbit-invariant `cab5_sup` families), closing `326 / 327` (`169 excluded_4part_at_I`, `66 excluded_clique`, `50 dead_at_I`, `41 excluded_lb`). The lone unresolved orbit `[0,10,11,12,13,14,15,16,17,18,20]` (size `12`, `m11_four_only`) closed in `e57_m11_final.jsonl` in `14.5 s` (`n_S = 43`, `nodes = 6,838`).
- *Maximal non-`NINE` super-configs ([`results/e57_super_configs.json`](results/e57_super_configs.json)):* Direct shortcuts at `m = 12` (`[10..21]`), `m = 13` (`[0,10..21]`), and `m = 21` (`E57 \ {9}`) remained `unresolved` within a 12–51 s budget, motivating the full `m = 11` sweep.
- *Caveat on `dead_at_I` vs `W = ∅`:* `dead_at_I` certifies only `I/3 ∉ W(idx)` (i.e., `min_cover(idx, I/3) = +∞`), **not** `W(idx) = ∅` over all states (see §6).

---

## 4. `real2` Numerical Screen at `G = I/3` (`numerical`, `results/real2_orbits.jsonl`)

Projective `O(3, ℤ)` (order `24`) preserves `real2` (`49` rays, `26` bases) and `REAL9 = [1,2,3,4,5,6,7,12,13]`. All **`80 / 80` orbits (`1,253` configs)** closed with **`0` unresolved** at `G = I/3`:

| Family (`tag`) | `m` | `T(m)` | Orbits | Configs | `dead_at_I` | `excluded_lb` | `min_lb` | Exact all-state? |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `real9_sub8` | 8 | 5 | 2 | `9` | 1 (`3` cfgs) | 1 (`6` cfgs) | `9.0` (complete) | **Yes (`exact`, `≥ 6`)** |
| `real9` | 9 | 4 | 1 | `1` | 0 | 1 (`1` cfg) | `6.0` (complete) | **Yes (`exact`, `≥ 6`)** |
| `real9_ext10` | 10 | 4 | 3 | `17` | 0 | 3 (`17` cfgs) | `4.023529` | **Yes (`exact`, `≥ 5`)** |
| `real9_ext11` | 11 | 4 | 11 | `136` | 0 | 11 (`136` cfgs) | `4.020669` | **Yes (`exact`, `≥ 5`)** |
| `real10_sub9_ext11` (`[0] + 8of9 + 2 out`) | 11 | 4 | 53 | `1,080` | 7 | 46 | `4.020356` | `numerical` at `I/3` |
| `ck_*` (Peres/CK & `ROT4` seeds) | 8–11 | 4–5 | 10 | `10` | 7 | 3 | `4.028592` | `negative search` at `I/3` |
| **Total** | | | **80** | **`1,253`** | **15** | **65** | | **`0` unresolved** |

---

## 5. `u12` and `gauss2` Screens at `G = I/3` (`numerical` / `negative search`)

### 5.1 Exhaustive `u12` 10- and 11-basis extensions of Cabello's `NINE` (`numerical`, `results/u12_cab9_all_orbits.jsonl`)
In `u12` (`183` rays, `67` bases), the monomial group `G1728` (order `1,728`) has stabilizer `|Stab(cab9)| = 432` on `cab9 = [1,3,5,7,9,11,13,15,17]`. With `67 − 9 = 58` outside bases, `Stab(cab9)` partitions:
- `m = 10` (`C(58, 1) = 58` configs) into **`4` orbits** (sizes `[1, 9, 12, 36]`): `3 excluded_integrality` (`22` cfgs) + `1 excluded_4part_at_I` (`36` cfgs).
- `m = 11` (`C(58, 2) = 1,653` configs) into **`26` orbits**: `3 excluded_integrality` (`39` cfgs) + `23 excluded_4part_at_I` (`1,614` cfgs).
- **All `30 / 30` orbits (`1,711` configs, full minimal ray sets `nw ∈ [217, 6561]`)** have `proj_lp = 4.0` (`full_lp = 4.0` on 3, `cg_lp = 4.0` on 27) and close at `G = I/3` (`6 excluded_integrality [61 cfgs]`, `24 excluded_4part_at_I [1,650 cfgs, n_S ∈ [14, 30], nodes ∈ [39, 820]]`, **`0` unresolved**).
- Under `G1728`, `cab9` has **4** copies in `u12` (`max pairwise overlap = 3`, `min pairwise union = 15 > 11`), so their `m = 10, 11` extensions are **strictly pairwise disjoint**: **`4 × 58 = 232`** ten-basis + **`4 × 1,653 = 6,612`** eleven-basis = **`6,844` disjoint extensions** (+ `4` copies = `6,848`) closed at `G = I/3`.

### 5.2 High-value `u12` and `gauss2` seeds (`negative search`, `results/u12_gauss2_final.jsonl`)

| Library | `m` | Seeds | `dead_at_I` | `excluded_lb` (`min..max`) | `excluded_clique` | `excluded_kpart_at_I` | `excluded_integrality` | Unresolved |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| `u12` | 8 | 20 | 3 | 10 (`5.086957..9.0`) | 5 (`lb=6.0`) | 2 | 0 | **0** |
| `u12` | 9 | 17 | 3 | 9 (`4.022312..5.0`) | 3 (`lb=5.0`) | 0 | 2 | **0** |
| `u12` | 10 | 20 | 1 | 12 (`4.026706..5.0`) | 0 | 5 | 2 | **0** |
| `u12` | 11 | 18 | 2 | 11 (`4.020088..4.375`) | 0 | 3 | 2 | **0** |
| **`u12` total** | **8–11** | **75** | **9** | **42** | **8** | **10** | **6** | **0** |
| `gauss2` | 8 | 24 | 21 | 3 (`5.125..5.416667`) | 0 | 0 | 0 | **0** |
| `gauss2` | 9 | 27 | 18 | 9 (`4.071429..4.8`) | 0 | 0 | 0 | **0** |
| `gauss2` | 10 | 26 | 18 | 8 (`4.028169..4.8`) | 0 | 0 | 0 | **0** |
| `gauss2` | 11 | 27 | 13 | 14 (`4.020073..4.5`) | 0 | 0 | 0 | **0** |
| **`gauss2` total** | **8–11** | **104** | **70** | **34** | **0** | **0** | **0** | **0** |

- **Organic `cab9` rediscovery (`u12_dualrev`):** Among the `75` `u12` seeds (spanning 2-MUB extensions, MUB+axis, axis-sharing, round-2 seeds, and dual-reversed high-covering 5-basis sets), the **6** `excluded_integrality` rows (`LP = 4.0`) are *precisely* the 6 seeds containing a `G1728`-copy of `cab9` (rediscovered automatically by `u12_dualrev`). All `69` strictly `cab9`-free seeds closed without hitting `LP = 4.0`.
- **Methodological note on `gauss2` `near5` seeds:** `round2/anystate/results/jobs.json` lacked an `'lp'` key, so `run_u12_gauss2.py` defaulted its sort key to `99.0` and loaded the first 8 round-2 `gauss2` 5-basis near-misses in file order (all 24 derived `m = 8..11` extensions were `dead_at_I`).

---

## 6. Marginal Regions `W` and Non-Maximal State Probes (`numerical`)

Logged in [`results/real5x11_reversed.json`](results/real5x11_reversed.json), [`results/real9_w.json`](results/real9_w.json), [`results/nonmax_probes.json`](results/nonmax_probes.json), [`results/nonmax_kpart_checks.json`](results/nonmax_kpart_checks.json), and [`results/nonmax_kpart_extra.json`](results/nonmax_kpart_extra.json). All CG runs strictly enforced `filter_seeds=True` and verified `G ∈ W` on the full minimal-ray-set list before reporting any non-maximal exclusion.

| Configuration | `m` | `W` exact/outer (`nw / total`) | `G_ii` range | `max \|Re G_ij\|` | `max \|Im G_ij\|` | Non-maximal `G ∈ W` outcome |
|---|---:|---|---|---|---|---|
| `rev_real5x11` | 11 | Complete `W_R` (`46,656 / 46,656`, `act=339`) | `[0.28, 0.36]` | `0.044516` (`01`), `0.044431` (`02,12`) | — (real part) | 5/6 diag CG `lb ∈ [4.082, 6.0]`; 6th + `diag(0.36,0.32,0.32)` + 3 off-diag all refuted `K=4` (`60..411` nodes). *Also proved `exact` all-state `= 5`.* |
| `real2 REAL9` | 9 | Complete (`729 / 729`, `act=80`) | `[0.28, 0.36]` | `0.0` | `0.0` | Purely diagonal `W`. *Proved `exact` all-state `≥ 6`.* |
| `real2 REAL9+[0]` | 10 | Complete (`217 / 217`, `act=92`) | `[0.28, 0.36]` | `0.0` | `0.0` | Purely diagonal `W`. *Proved `exact` all-state `≥ 5`.* |
| `real2 REAL9+[0,22]` | 11 | Complete (`651 / 651`, `act=162`) | `[0.27761, 0.36148]` | `0.09195` | `0.0` | *Proved `exact` all-state `≥ 5`.* |
| `real2 REAL9+[22,23]` | 11 | Outer `W_sub` (`2,500 / 6,561`) | `[0.16522, 0.45994]`* | `0.18221`* | `0.0` | Verified `G ∈ W` pts closed (`5`-clique & `kpart`, `514` nodes). *Proved `exact` all-state `≥ 5`.* |
| `E57 [1..8]` (`8of9`) | 8 | Complete (`405 / 405`, `act=48`) | `[0.22331, 0.42857]` | `0.0` | `0.0` | 4/4 samples `6`-clique. *Proved `exact` all-state `≥ 6`.* |
| `E57 [11,12,14,15,16,17,19,20]` | 8 | Complete (`6,561 / 6,561`, `act=227`) | **`[0.33333, 0.33333]`** | **`0.0`** | **`0.0`** | Numerically **`W = {I/3}`** (`\|Stab\|=144`, `sz=3`) + `6`-clique at `I/3`! |
| `E57 [3,6,7,10,11,12,14,16]` | 8 | Outer `W_sub` (`2,500 / 6,561`) | `[0.19905, 0.48547]`* | `0.13242`* | `0.12261`* | Verified `G ∈ W` sample closed by **`6`-clique** (`2.3 s`). |
| `E57 [1,3,5,7,10,11,14,16]` | 8 | Sample of `dead_at_I` (1 of 20) | `eig [0.38847, 0.33824, 0.27330]` | ≠ 0 | ≠ 0 | **`I/3 ∉ W` yet `W ≠ ∅`**; verified point closed by **`6`-clique** (`3.6 s`). |
| `u12 cab9+[2]` | 10 | Complete (`1,377 / 1,377`, `act=85`) | `[0.17839, 0.42857]` | `0.0` | `0.0` | Purely diagonal `W`; samples closed by **`5`-clique**. |
| `u12 cab9+[0,2]` | 11 | Complete (`353 / 353`, `act=72`) | `[0.17839, 0.42857]` | `0.0` | `0.0` | Purely diagonal `W`; samples closed by `5`-clique & `kpart` (`n_S=11, 5` nodes). |
| `u12 cab9+[20]` | 10 | Complete (`2,187 / 2,187`, `act=182`) | `[0.17839, 0.42857]` | `0.07800` | `0.07838` | Off-diagonals open; samples closed by `5`-clique & `kpart` (`n_S=18, 18` nodes). |
| `gauss2 [3,4,5,6,7,8,10,11,12,23,36]` | 11 | Outer `W_sub` (`2,500 / 5,049`) | — | — | — | **`W_sub = ∅ ⇒ W = ∅`**. |

*\*Asterisk marks outer approximations `W_sub ⊇ W` computed on a `2,500`-word subset.* On `[11,12,14,15,16,17,19,20]` and `[0,11,12,14,15,16,17,19]`, outer `W_sub` showed nonzero off-diagonals whose extreme points were rejected when tested on all `6,561` words (`W` collapsed to `{I/3}` for `[11,12,14,15,16,17,19,20]`).

- **`dead_at_I` sample (`E57 m = 8`):** Among `20` randomly sampled `dead_at_I` orbits (`nonmax_probes.json`), **`19` had `W = ∅`** and **`1`** (`[1,3,5,7,10,11,14,16]`) had **`W ≠ ∅` missing `I/3`**, closed at its witness state by a 6-clique.

---

## 7. Open Boundaries & Remaining Gaps

- **Non-maximal states (`G ≠ I/3`):** Globally certified (`exact`) only for the `6,446` newly implied configurations (Table 2.3) plus the `92` `round3/` `E57` supersets of `NINE` and their `3,627` `m = 9, 10` monotonicity sub-configs. The remaining unrelated `E57` (`m = 8..11`), `real2` (`real10_sub9_ext11` and outside), `u12`, and `gauss2` configurations are closed at **`G = I/3` only** (`numerical`), with targeted non-maximal probes.
- **Unenumerated library orbits:** Full `O(3, ℤ)` enumeration of `real2` outside `REAL9`-adjacent families, and full `G1728`/symmetry enumeration of `cab9`-free `u12` and `gauss2` `m = 8..11` orbits, remain unenumerated.
- **Continuous / non-projective larger-party settings:** Arbitrary continuous `m ∈ {8..11}` projective tuples outside `{E57, real2, u12, gauss2}` and non-projective POVM configurations remain open globally.
- **Suggested follow-ups:** Exact all-state certification of `[11,12,14,15,16,17,19,20]` (via exact `W = {I/3}` duals + 6-clique at `I/3`) and the 30 `u12` `Stab(cab9)` extension orbits over `ℤ[ζ₁₂]`, plus upgrading the `E57 m = 11` witness sets `S_words` where non-maximal `W` is nontrivial.

---

## 8. Exact Standalone Verification & Key Files

All exact verifiers run on stock system **Python 3.9+ (standard library ONLY, zero repo/third-party imports, assertions enabled, inside sandbox)** in **~14 seconds total**:

```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round4/lib8to11
bash verify_all.sh
```

What [`verify_all.sh`](verify_all.sh) runs:
1. `shasum -a 256 -c SHA256SUMS` (`REPORT.md`, `verify_all.sh`, all 4 standalone exact verifiers, `reconcile_results.py`, all 15 `certs/*.json`, and all 15 canonical `results/` files — 37 files total).
2. `-O` fail-closed assertion guard checks on all 5 stdlib scripts.
3. `python3 -B verify_real_exact.py --selftest --check-real9-orbits certs/cert_real*.json certs/cert_rev_real5x11.json` — Sylvester's criterion over `ℤ`, exact `1,259,712`-word upper bound & non-redundancy, `O(3, ℤ)` orbit exhaustion, and **`199/199`** hostile/boundary mutations rejected (incl. `det(M) = 0`, leading 2×2 minor `= 0`, `bool`/`float` injection, unexpected proof keys, forged `F` node).
4. `python3 -B independent_real_check.py certs/cert_real*.json certs/cert_rev_real5x11.json` — zero-shared-import exact `Fraction` `LDLᵀ` factorization + independent `1,259,712`-word witness check.
5. `python3 -B verify_e57_8of9.py --selftest certs/cert_e57_8of9_clique6.json` (`18/18` hostile/boundary controls rejected + `G432` transitivity on all 9 subsets) and `python3 -B independent_e57_check.py certs/cert_e57_8of9_clique6.json` (zero-shared-import exact `ℚ(√-3)` Hermitian `LDLᵀ`).
6. `python3 -B reconcile_results.py` — asserts exact consistency of every JSON/JSONL count above, uniqueness of orbit reps, witness field presence (`S_words`, `clique_words`, `dead_word`), exact `real2` monotonicity inclusions (`6,446`), and full exact `G432` orbit partitions of `C(22, 8) = 319,770` and `C(22, 11) = 705,432`.

**Key files in `round4/lib8to11/`:**
- **Exact verifiers & manifest:** [`verify_all.sh`](verify_all.sh), [`SHA256SUMS`](SHA256SUMS), [`verify_real_exact.py`](verify_real_exact.py), [`independent_real_check.py`](independent_real_check.py), [`verify_e57_8of9.py`](verify_e57_8of9.py), [`independent_e57_check.py`](independent_e57_check.py), [`reconcile_results.py`](reconcile_results.py).
- **Exact certificates (`certs/`, 15 files):** `cert_rev_real5x11.json`, `cert_real9_k5.json`, `cert_real9_plus0.json`, `cert_real11_{0_8,0_22,8_9,8_10,8_14,8_15,8_16,8_22,8_23,8_24,22_23}.json`, `cert_e57_8of9_clique6.json`.
- **Generators & screening drivers:** [`engine.py`](engine.py), [`build_real_certs.py`](build_real_certs.py), [`run_controls_and_real.py`](run_controls_and_real.py), [`run_e57.py`](run_e57.py), [`resolve_e57_m8.py`](resolve_e57_m8.py), [`run_e57_9to11.py`](run_e57_9to11.py), [`run_e57_kpart.py`](run_e57_kpart.py), [`run_e57_m11_all.py`](run_e57_m11_all.py), [`resolve_last_m11.py`](resolve_last_m11.py), [`run_u12_gauss2.py`](run_u12_gauss2.py), [`resolve_u12.py`](resolve_u12.py), [`probe_nonmax.py`](probe_nonmax.py).
- **Canonical results (`results/`):** `positive_controls.json`, `real5x11_reversed.json`, `real9_w.json`, `real2_orbits.jsonl`, `e57_m8_final.jsonl`, `e57_m9to11_kpart.jsonl`, `e57_m11_final.jsonl`, `e57_m11_pass3.json`, `e57_monotonicity_final.json`, `e57_super_configs.json`, `u12_cab9_all_orbits.jsonl`, `u12_gauss2_final.jsonl`, `nonmax_probes.json`, `nonmax_kpart_checks.json`, `nonmax_kpart_extra.json` (intermediate pass logs also retained in `results/`).
