# Round 8 Track `hunt_alg_povm` — General-POVM Algebraic & Hybrid Library Hunt

**Scope & Claim Status:** PC-1816 Tier 1.1a — eliminating the projective-Bob blind spot across algebraic `m = 5` (`T = 8`), `m = 6` (`T = 7`), `m = 7` (`T = 6`), and hybrid non-projective Alice libraries (plus `m = 8..11` Peres-33 `p7` extensions, `T(8) = 5`, `T(9) = T(10) = T(11) = 4`) against **arbitrary finite complex (non-projective) Bob POVMs**, at both `G = I_3 / 3` and extreme non-maximal states `G in W`.

**Global PC-1816 Status:** Unrestricted two-qutrit minimum question product remains **OPEN** (`5 x 9 = 45` unbeaten; `0` games with product `<= 44` found, `0` unresolved alarms across `8,002` raw tasks + `27/27` exhaustive `comp=True` `Peres-33 p7+k` orbits + `604` non-maximal state probes).

**Claim Labels Used Throughout:**
- `exact` — zero-float exact algebraic verification over `Q(sqrt(2))`, `Z[sqrt(2)]`, `Z[sqrt(-3)]`, or `Z[omega]` replayed inside the sandbox on stock macOS `python3 -B` (3.9.6, stdlib only).
- `numerical` — floating-point SDP / HiGHS LP / MILP / column generation (Clarabel `tol ~ 1e-9`) with rigorous `mu_cut` dual thresholding (`mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)` strictly before `msum = float(mu.sum())`).
- `negative search` — finite family or orbit screening yielding no `< 45` counterexample within the listed scope.
- `literature` — prior repository or published results cited for context.

---

## 1. Headline Findings

1. **Exact All-Real `7 x 7 = 49` Two-Qutrit Zero-Error Game over `Q(sqrt(2))` (`exact`, new within this repository):**
   - Serialized in [`certs/peres33_7x7_real_game_r8.json`](certs/peres33_7x7_real_game_r8.json) (`10,359 B`), independently verified over `Q(sqrt(2))` in [`verify_receipts_r8.py`](verify_receipts_r8.py) (`14/14` hostile negative controls rejected).
   - State `|Phi_3> = (|00> + |11> + |22>)/sqrt(3)` (`G = I_3/3`); winning predicate accepts `(a, b | x, y)` iff `<u_{x,a}, v_{y,b}> != 0` (exact quantum win probability `1`).
   - **Alice (`7` disjoint real ONBs, `21` distinct rays, `21` outcomes):** the unique `O(3,Z)`-invariant 7-basis subset `p7 = [0, 10, 11, 12, 13, 14, 15]` of Peres-33 (`|Stab| = 24`).
   - **Bob (`6` real ONBs + `1` four-outcome regular tetrahedron POVM, `22` total outcomes):** the unique `O(3,Z)`-invariant 6-basis `sqrt(2)`-subset `[2, 3, 5, 6, 8, 9]` of Peres-33 (`855` Alice words covered each) plus the regular tetrahedron POVM `B_6 = {(1,1,1), (1,1,-1), (1,-1,1), (1,-1,-1)}` with exact rational unit-ray weights `3/4` each (unnormalized weight `1/4`, `sum = I_3`, pairwise `cos^2 theta = 1/9`, `747` words covered). This single 4-outcome POVM replaces all three 45-degree bisector ONBs `[1, 4, 7]` of Cabello's projective Peres-33 `7 x 9 = 63` game (`literature`: Cabello, *PRL* 134, 010201 (2025), Conjecture 2; Trandafir & Cabello, *PRA* 111, 022408 (2025)).
   - **Exact classical check (`exact`):** `2,187 / 2,187` Alice words excluded (`0` uncovered); reversed `7 x 7` game (Alice plays `6` ONBs + `1` tetrahedron, Bob plays `p7`) excludes `2,916 / 2,916` Bob words (`0` uncovered). Every Bob setting is indispensable: dropping any `B_0..B_5` leaves `36` uncovered words, and dropping `B_6` leaves `48` uncovered words (`drop1 = [36, 36, 36, 36, 36, 36, 48]`). Exhaustive search over all `3^7 * (3^6 * 4) = 6,377,292` deterministic classical strategies gives exact classical value **`48 / 49`**, attained by `252` Alice words (e.g., `w = (0,0,0,0,1,1,1)`, `b = [0,0,2,2,1,2,0]`).
   - **Comparison (`literature` / `exact`):** Strictly beats the repository's all-real `5 x 11 = 55` game (`followup/real-analogue-game.json`, 9 ONBs + 2 eight-outcome POVMs) by **6** settings, cuts Cabello's projective Peres-33 `7 x 9 = 63` by **14** settings (`22` vs `27` Bob outcomes), and **ties** the complex Fourier `F7` `7 x 7 = 49` record using purely real `Q(sqrt(2))` rays with full cubic `O(3,Z)` symmetry.
   - **Lower bound on `Peres-33 p7` (`numerical` / `negative search`):** `K = 6` (`7 x 6 = 42`) is refuted at `G = I_3/3` in `66` DFS nodes (`hunt_p12_real_ks_r8.jsonl`) and on `12 / 12` extreme non-maximal vertices `G in W` up to `||G - I_3/3||_F = 0.116718` (`escalation_and_nonmax_r8.json`). Full all-state `Z[sqrt(2)]` certification of `p7` (`span = 0.2013` inside the `1/24`-th `O(3,Z)` fundamental chamber) remained unresolved within a `220.6 s` budget and is flagged as a clean follow-up target.

2. **`23,815 / 23,816` (`99.9958%`) of ALL `m = 5, 6, 7` Peres-33 Configurations Proved Exact All-State over `Z[sqrt(2)]` (`exact`):**
   - For real Alice measurements, taking entrywise real parts of Bob's conditional operators preserves every Born probability (`followup/README.md`), so pure `Z^6` real symmetric dual matrices `H` certify impossibility over **all** complex pure/mixed two-qutrit states (including rank-deficient marginals) and **all** finite complex Bob POVMs.
   - Across `C(16,5) + C(16,6) + C(16,7) = 4,368 + 8,008 + 11,440 = 23,816` configurations (`249 + 432 + 597 = 1,278` projective `O(3,Z)` orbits, `|O(3,Z)/{+-I}| = 24`):
     - `m = 5`: **`249 / 249` orbits (`4,368 / 4,368` configs, `100%`)** certified `empty_W`.
     - `m = 6`: **`432 / 432` orbits (`8,008 / 8,008` configs, `100%`)** certified (`431` `empty_W` + `1` live root `8`-clique `[2,3,5,6,8,9]`, `sz = 1`).
     - `m = 7`: **`596 / 597` orbits (`11,439 / 11,440` configs, `99.991%`)** certified (`593` `empty_W` + `3` live root `7`-cliques `[0,2,3,5,6,8,9]` [`sz = 1`], `[1,2,3,5,6,8,9]` [`sz = 3`], `[2,3,5,6,8,9,10]` [`sz = 6`]). Only `p7 = [0,10,11,12,13,14,15]` (`sz = 1`) remains numerical (`K = 6` refuted at `I_3/3` + `12/12` extreme non-max).
   - **Self-testing observation (`numerical`):** `Peres-33`'s unique live `m = 6` orbit `[2,3,5,6,8,9]` (Bob's `6` ONBs in the `7 x 7` game!) and its three `m = 7` live supersets exhibit `max ||G - I_3/3||_F <= 1e-9` across `30` traceless real symmetric objective directions (`results/peres33_4_ext_resolved_r8.json`), indicating `W` is pinned to `{I_3/3}` at solver tolerance; in contrast `p7` has `max ||G - I_3/3||_F = 0.116717905`.

3. **Priority #1 Mystery `sqrt2_real_ext` `4/729` Tuple Proved `W = empty` Over All States (`exact`):**
   - The Round 5 `seed = 104` top near-miss `sqrt2_real_ext` `m = 6` `[3, 5, 10, 14, 16, 29]` (`4/729` uncovered projectively, `nr = 17, nl = 64, nw = 405`) is **not** a hidden non-projective game: it has an exact `46`-cut pure-`Z^6` `empty_W` certificate over `Z[sqrt(2)]` (`certs/flagships_zsqrt2_r8.json.gz`). Likewise `m = 5` `7/243` `[3, 10, 16, 28, 32]` (`36` cuts) and `m = 7` `6/2187` `[0, 4, 6, 10, 14, 21, 29]` (`36` cuts) are certified `empty_W`, along with `Real 5 x 11` Alice-5 (`9`-clique over `Z`, `160` cuts) and the lowest-uncovered `CK-31` and `YuOh_13_step1` `m = 5, 6, 7` tuples (`empty_W` over `Z`).

4. **Exact All-State `Z[sqrt(-3)]` Flagship Bundle (`exact`, `0` G-splits):**
   - [`certs/flagships_zsqrt3_r8.json.gz`](certs/flagships_zsqrt3_r8.json.gz) (`395,729 B`) proves `min > floor(44/m)` over all complex states and all finite complex POVMs for **`12 / 13` canonical `Stab(Titov-12)` (`|G| = 108`) orbits = `123` configurations**, covering **`49 / 50`** flagship specifications with **`0` G-splits**:
     - `Cabello-5` (`m = 5, K = 8`, `1/1`, orbit size `3`)
     - All **`7 / 7`** `F7` drop-1 subsets (`m = 6, K = 7`, `3` orbits = `21` configs: `drop_I3` `empty_W` + two tree orbits)
     - All **`17 / 17`** `Cabello-5 + 1` E57 extensions (`m = 6, K = 7`, `3` orbits = `51` configs)
     - All **`12 / 12`** `Cabello-5 + 1T` E57+Titov hybrid extensions (`m = 6, K = 7`, `3` orbits = `36` configs)
     - All **`12 / 12`** `4MUB + 1T` Hesse+Titov hybrid extensions (`m = 5, K = 8`, `2` orbits = `12` configs, both root `9`-cliques)
   - Only `mubf6_75_m7` (`E57 [0,10,11,12,14,16,19]`, best non-`F7` `m = 7` Fourier tuple, `LP = 7.5`, `K = 6` refuted numerically in `12` nodes) remained unresolved within `240.0 s` (and `292.7 s` follow-up, `7` G-splits).

5. **Comprehensive Negative Search & Zero Unresolved Alarms (`numerical` / `negative search`):**
   - **`8,002` raw tasks** (`7,974` `comp=True`, `28` `comp=False` of which `19` are superseded by the exhaustive `comp=True` `Peres-33 p7+k` sweep and `9` are `s2ext_p7_plus2 m=9` excluded by `kpart_refute` on valid subsets of `2,600` words), plus **`27 / 27` exhaustive `O(3,Z)` orbits (`255` configs, `100% comp=True`)** of `Peres-33 p7 + k` (`k = 1..4, m = 8..11`), and **`604` non-maximal state probes** across all stages.
   - All `4` raw alarms (`1` in `hunt_p345`, `3` `comp=False` `Peres-33 p7+k m=11` rows in `peres7_and_disjoint`) and all `4` initial `4.0 s`-cap `escalation` alarms are **completely resolved** (`0` unresolved alarms).

---

## 2. Live Positive, Negative, and `mu_cut` Controls (`numerical`, `6 / 6` PASSED)

Receipt: [`results/positive_controls_r8.json`](results/positive_controls_r8.json) (`3,991 B`, total `8.886 s`). All four record structures — including three where projective-only Bob leaves uncovered words — are recovered by **unseeded** general-POVM column generation (`povm_core_r8.py`):

| Control | Shape (prod) | `nw` (`comp`) | Proj-only uncov | Unseeded CG `LP` / `LB` (`complete`) | Unseeded MILP | Recovered Bob outcomes | Time (s) |
|---|---|---:|---:|---:|---:|---|---:|
| `cabello_5x9` | `5 x 9` (`45`) | `243` (`True`) | `0` | `9.0` / `9.0` (`True`) | `9` | `[3]*9` | `3.002` |
| `real_5x11` | `5 x 11` (`55`) | `243` (`True`) | `3` | `10.5` / `10.5` (`True`) | `11` | `[3]*9 + [14, 15]` (explicit witness `[3]*9 + [8, 8]`) | `0.274` |
| `titov_4x12` | `4 x 12` (`48`) | `81` (`True`) | `81` | `12.0` / `12.0` (`True`) | `12` | `[4]*12` | `1.626` |
| `fourier7_7x7` | `7 x 7` (`49`) | `2,187` (`True`) | `84` | `7.0` / `7.0` (`True`) | `7` | `[3]*6 + [4]` (`trine+e_2` covers `1,080`) | `3.362` |
| `negative_W_empty` | `E57 [0..6,10]` (`m=8`) | `243` (`True`) | — | `at_I_in_W = False`, `w_status = W_empty` | — | `alarm = False` | `0.043` |
| `mu_cut_unit_test` | `mu_cut = 1e-9` | — | — | `200,000 x 5e-10`: naive `4.0001` vs rigorous `4.0` | — | AST/line order `L378 < L379`, `L426 < L427` | — |

Fourier matrix convention throughout: `F_{jk} = omega^{jk} / sqrt(3)` (`omega = exp(2 pi i / 3)`), symmetric (`F^T = F`), unitary (`F^\dagger = \overline{F}`), with `F7` consisting of `I_3` and `D(0, b) F` (`b = 0..5`, `zeta = exp(i pi / 3)`), matching `E57 [0, 10, 11, 12, 13, 14, 15]`.

---

## 3. General-POVM Screening Coverage & `comp=True/False` Accounting (`numerical` / `negative search`)

| Stage / Receipt | Raw tasks | `comp=True` | `comp=False` | Configs covered | `W_empty` | `live_at_I` | `dead_I_live_W` | Non-max probes | Raw alarms | Resolution |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `hunt_p12_real_ks_r8` (P1–P2, `18` libs) | `4,980` | `4,980` | `0` | `51,523` | `4,956` | `17` | `7` | `21` | `0` | — |
| `hunt_p345_r8` (P3–P5, `60` families) | `2,127` | `2,127` | `0` | `2,127` | `1,383` | `739` | `5` | `288` | `1` | Exact `G432[216]` match to `F7` |
| `peres7_and_disjoint_r8` (`17` families) | `895` | `867` | `28` | `895` | `665` | `219` | `11` | `199` | `3` | All `3` superseded by exhaustive `p7+k` |
| **Subtotal (raw screening)** | **`8,002`** | **`7,974`** | **`28`** | **`54,545`** | **`7,004`** | **`975`** | **`23`** | **`508`** | **`4`** | **`0` unresolved** |
| `escalation_and_nonmax_r8` (`p7+k` exh.) | `27` | `27` | `0` | `255` | `0` | `27` | `0` | `26` | `4` | Passed to `peres33_4_ext_resolved_r8` |
| `escalation_and_nonmax_r8` (deep non-max) | `11` | `11` | `0` | `11` | `0` | `8` | `3` | `54` | `0` | `54 / 54` excluded |
| `peres33_4_ext_resolved_r8` (`4` orbits) | `4` | `4` | `0` | `47` | `0` | `4` | `0` | `16` | `0` | **`4 / 4` excluded** (`16/16` non-max) |
| **Total non-max probes (all stages)** | — | — | — | — | — | — | — | **`604`** | — | **`0` unresolved alarms** |

*Note on the `28` raw `comp=False` rows in `peres7_and_disjoint_r8.jsonl`:*
- `19` rows (`7` `m = 10`, `12` `m = 11`) are `Peres33_ext_of_p7` (`nw = 2,600` sampled); all `19` (including all `3` raw alarms: `p7+[2,4,5,8]`, `p7+[3,5,6,9]`, `p7+[3,6,7,9]`) are completely superseded by the exhaustive `27`-orbit `comp=True` `Peres-33 p7+k` sweep (`m = 8`: `2` orbits / `9` cfgs; `m = 9`: `5` / `36`; `m = 10`: `9` / `84`; `m = 11`: `11` / `126`).
- `9` rows are `s2ext_p7_plus2` (`m = 9, T = 4`, `nw = 2,600` sampled out of `10,935` or `19,683` minimal raysets). Each was excluded at `G = I_3/3` by `kpart_refute` (`alarm = False`). By monotonicity of word covering, refuting a `K`-partition on a finite subset of valid words at a verified `G in W` (using the full line/plane geometry) is a valid lower bound `min > K` on the full word set.

### Key Screening Breakdown
- **Priority #1–#2 (`hunt_p12_real_ks_r8`, `18` real/KS/icosahedral libs, `4,980` tasks, `51,523` configs, `350.89 s`):**
  - `Peres_33` (`33v/72e/16b`, exhaustive `O(3,Z)`): `1,278` orbits (`23,816` configs) -> `1,273` `W_empty`, `5` `live_at_I` (`0` alarms).
  - `YuOh_13_step1` (`25v/48e/16b`, exhaustive `O(3,Z)`): `1,131` orbits (`23,816` configs) -> `1,131 / 1,131` (`100%`) `W_empty`.
  - `CK_31` (`31v/71e/17b`, top-ranked `O(3,Z)` orbits): `454` orbits (`1,774` configs) -> `454 / 454` `W_empty`.
  - Remaining 15 libs (`sqrt2_real`, `sqrt2_real_ext`, `sqrt2_bub_wide`, `sqrt2_complex`, `Peres_57_comp`, `CK31_orth_comp`, `YuOh_13_step2_c3`, `real2_49v`, `Zsqrt2_mix_33`, `phi_real`, `phi_real_clos`, `H3_icosa_clos`, `H3_icosa_orth`, `Zphi2_icosa`, `real2_orth_comp`): `12` `live_at_I` + `7` `dead_at_I_live_W`, all excluded (`live_at_I` methods: `5` `clique`, `8` `cg_lb`, `2` `cg_lb_esc`, `2` `kpart_refute`).
  - Why `99.5%` (`4,956 / 4,980`) of shared-ray algebraic tuples are `W_empty`: ray-sharing creates tight cone conflicts collapsing `W`, so live configurations concentrate on disjoint or near-disjoint bases (`nr >= 3m - 1`).
- **Priority #3 (`hunt_p345_r8`, `1,084` Fourier tasks, `250` non-max probes):**
  - `F7_drop1` (`7/7`): `drop_I3` is `W_empty`; all `6` `drop_D(0,b)F` achieve `LP = LB = 10.0` (`10/10` non-max each).
  - `Cab5_plus1_E57` (`17/17`): all `17` have `LP = LB = 9.0`. `Cab5_plus1_Fourier` (`284/284`, `q in {3..18}`): `min_lp = 9.0`, `min_lb = 8.0`.
  - Generalized Fourier `single_axis` & `multi` (`q in {3..24}`) and `mubF6_s6_attack`: `10` `m = 7` rows matched `F7`'s incidence histogram `{2: 75, 4: 12, 7: 3}` (`9` refuted by `kpart_refute`, `1` raw alarm `q6_((0,0),(0,2),(0,4),(3,1),(3,3),(3,5))` = `E57 [0,10,12,14,17,19,21]`, proved `G432[216]`-equivalent `((1,2,0), 0, 0, False)` to `F7 = [0,10,11,12,13,14,15]` in exact `Z[sqrt(-3)]`, whose all-state `min = 7` is frozen in `round7/fourier7`). Best non-`F7` `m = 7`: `mubF6_s6:000|001|002|004|010|013` (`E57 [0,10,11,12,14,16,19]`, `LP = 7.5`, `K = 6` refuted in `12` nodes).
- **Priority #4 (`hunt_p345_r8`, `550` cyclotomic/root tasks across `11` libs, `9` non-max probes):** `537` `W_empty`, `8` `live_at_I` (`7` `u15`, `1` `u8`), `5` `dead_at_I_live_W` (`1` `gauss2`, `1` `u12`, `3` `u18`); `0` alarms.
- **Priority #5 (`hunt_p345_r8`, `493` hybrid non-projective Alice tasks, `29` non-max probes):** `Cab5_plus1T` (`12/12`, `LP = LB = 9.0`), `4MUB_plus_1T` (`12/12`, `min_lb = 9.0`), `4MUB_plus_2T` (`20/20`, `min_lb = 7.4`), `F7_drop1/2/3_plus_trine`, `real2 + {P9, P10}`, `Peres33` + `36` newly extracted exact in-library 4-outcome rank-1 real POVMs; `0` alarms. `P3–P5` `live_at_I` exclusion methods: `143` `clique`, `15` `clique+cg`, `336` `cg_lb`, `2` `cg_lb_esc`, `242` `kpart_refute`, `1` `UNRESOLVED_TIGHT` (the `F7` duplicate above).
- **Disjoint-base & `p7` extensions (`peres7_and_disjoint_r8`, `895` tasks, `764.29 s`):** `Real 5 x 11` Alice-5 + `21` `m = 6` (`min_lp = 10.4, min_lb = 7.166667`) + `25` `m = 7` (`min_lp = 10.0, min_lb = 6.069364`), `Peres33_rev9` (`m = 9, 10`, `LP = LB = 7.0`), `s2ext_p7_plus1` (`31` `m = 8`, `comp=True`), `s2ext_p7_plus2` (`30` `m = 9`, `21` `comp=True` + `9` `comp=False`), and disjoint-base sweeps across `12` libraries (`0` non-`Peres33` alarms).

### Resolution of the 4 Remaining `Peres-33 p7+k` (`m = 10, 11`, `T = 4`) Orbits (`numerical`)

In `escalation_and_nonmax_r8.json`, `23 / 27` exhaustive `O(3,Z)` orbits of `Peres-33 p7 + k` (`k = 1..4`) were immediately excluded; `4` hit the `4.0 s` `kpart` cap (including `ext = [2,3,5,6]`, already `kpart`-refuted at `I_3/3` in `12,223` nodes / `|S| = 16`, failing only the `4.0 s` non-max cap). In `results/peres33_4_ext_resolved_r8.json`, all `16 / 16` extreme non-maximal vertices (`4` per orbit) were refuted via `kpart_refuted`, and all `4 / 4` were excluded at `G = I_3/3` via rigorous Farley lower bounds on balanced LP-dual-support subsets `supp(mu)` of the complete minimal raysets (using full line/plane geometry, valid lower bounds by monotonicity):

| `m` (`T`) | Extra bases (from `[1..9]`) | Orbit size | `nw` (`comp`) | `at_I` dual-support pool (`|S|`) | `at_I` Farley `LB` (`LP_sub`) | Extreme non-max excl. (`max ||G - I/3||_F`) |
|---|---|---:|---:|---|---:|---|
| `10` (`4`) | `[2, 5, 8]` | `8` | `13,851` (`True`) | `mu2_top` (`22` words) | **`4.300000`** (`4.300000`) | `4 / 4` (`0.092279`) |
| `11` (`4`) | `[1, 2, 5, 8]` | `24` | `10,611` (`True`) | `mu2_top` (`25` words) | **`4.266667`** (`4.266667`) | `4 / 4` (`0.092279`) |
| `11` (`4`) | `[2, 3, 5, 6]` | `3` | `18,225` (`True`) | `mu_comb` (`41` words; also `kpart` `12,223` nd) | **`4.025000`** (`5.649123`) | `4 / 4` (`0.125934`) |
| `11` (`4`) | `[2, 3, 5, 8]` | `12` | `21,141` (`True`) | `mu_comb` (`38` words) | **`4.045455`** (`5.741935`) | `4 / 4` (`0.106402`) |

*Honest note on `peres33_p7_deep.k6_refuted_at_I = False` in `escalation_and_nonmax_r8.json`:* That single diagnostic passed no `seed_wis` (`hard[:11]`) and stopped at `1` node; `hunt_p12_real_ks_r8.jsonl` refuted `K = 6` at `G = I_3/3` in `66` nodes (and `12/12` extreme non-maximal vertices in `escalation_and_nonmax_r8.json`).

---

## 4. Exact Certificates & Dual Zero-Shared-Import Verification (`exact`)

All certificate bytes are exact `os.path.getsize` values. Total `certs/` footprint = **`868,287 B` (`847.9 KiB` / `0.828 MiB`)**, well below the `250 MiB` total and `10 MiB` per-shard caps.

| Artifact (`certs/`) | Bytes | Field / Dual | Entries (configs) | Types | Word cuts (`sym`) | Tree nodes (`G`-splits) | `P`-leaves (`empty`) | Total PD evals | Distinct dual `M` / contexts |
|---|---:|---|---|---|---:|---:|---:|---:|---:|
| `flagships_zsqrt3_r8.json.gz` | `395,729` | `Z[sqrt(-3)]` (`Z^9`) | `12` (`123`) | `1` `empty_W`, `2` `clique`, `9` `tree` | `1,122` (`174`) | `1,554` (`0`) | `1,306` (`0`) | `1,379` | `876` distinct prune contexts |
| `flagships_zsqrt2_r8.json.gz` | `88,825` | `Z[sqrt(2)]` (`Z^6`) | `14` (`21`)* | `9` `empty_W`, `5` `clique` | `1,139` (`0`) | `0` (`0`) | `0` (`0`) | `136` | `136` distinct dual `M` |
| `peres33_emptyw_zsqrt2_r8.json.gz` | `373,374` | `Z[sqrt(2)]` (`Z^6`) | `1,273` (`23,804`) | `1,273` `empty_W` | `45,596` (`0`) | `0` (`0`) | `0` (`0`) | `1,273` | `1,267` distinct dual `M` |
| `peres33_7x7_real_game_r8.json` | `10,359` | `Q(sqrt(2))` | `1` (`7 x 7 = 49` game) | witness | — | — | — | — | `2,187` fwd / `2,916` rev words |
| **Total `certs/`** | **`868,287`** | — | **`1,300`** | — | **`47,857`** (`174`) | **`1,554`** (`0`) | **`1,306`** (`0`) | **`2,788`** | — |

*\*`flagships_zsqrt2_r8.json.gz` contains `4` live `Peres-33` `O(3,Z)` orbit reps (`sz = 1 + 1 + 3 + 6 = 11` configs) plus `10` direct single-configuration proofs (`3` `sqrt2_real_ext`, `1` `real5x11_alice5_m5`, `3` `CK-31`, `3` `YuOh_13_step1`).*

### Exact Entries in `flagships_zsqrt3_r8.json.gz` (`12 / 13` canonical `Stab(Titov-12)` orbits = `123` configs)
| Tag | `bases` | `titov` | `sz` | `m` | `K` | Proof type | Nodes | Word cuts | Sym cuts | Prunes |
|---|---|---|---:|---:|---:|---|---:|---:|---:|---:|
| `cabello5_m5` | `[0,10,13,18,21]` | `[]` | `3` | `5` | `8` | `tree` | `69` | `135` | `32` | `57` |
| `f7_drop1_m6` | `[10,11,12,13,14,15]` | `[]` | `3` | `6` | `7` | `empty_W` | `0` | `7` | `0` | `0` |
| `f7_drop1_m6` | `[0,10,11,12,13,15]` | `[]` | `9` | `6` | `7` | `tree` | `71` | `74` | `11` | `43` |
| `f7_drop1_m6` | `[0,10,11,12,13,14]` | `[]` | `9` | `6` | `7` | `tree` | `170` | `70` | `11` | `94` |
| `cab5_plus1_e57_m6` | `[0,1,10,13,18,21]` | `[]` | `27` | `6` | `7` | `tree` | `92` | `113` | `15` | `58` |
| `cab5_plus1_e57_m6` | `[0,10,11,13,18,21]` | `[]` | `18` | `6` | `7` | `tree` | `512` | `135` | `17` | `209` |
| `cab5_plus1_e57_m6` | `[0,10,11,14,16,19]` | `[]` | `6` | `6` | `7` | `tree` | `462` | `135` | `17` | `206` |
| `cab5_plus1T_m6` | `[0,10,13,18,21]` | `[0]` | `9` | `6` | `7` | `tree` | `71` | `118` | `23` | `58` |
| `cab5_plus1T_m6` | `[0,10,13,18,21]` | `[3]` | `9` | `6` | `7` | `tree` | `36` | `135` | `11` | `28` |
| `cab5_plus1T_m6` | `[0,10,13,18,21]` | `[6]` | `18` | `6` | `7` | `tree` | `71` | `122` | `5` | `51` |
| `mub4_plus1T_m5` | `[0,10,12,14]` | `[0]` | `3` | `5` | `8` | `clique` | `0` | `44` | `21` | `0` |
| `mub4_plus1T_m5` | `[0,10,12,14]` | `[3]` | `9` | `5` | `8` | `clique` | `0` | `34` | `11` | `0` |

*(Unresolved under timeout: `mubf6_75_m7` `[0,10,11,12,14,16,19]`, `sz = 3`, `m = 7, K = 6` — `240.0 s` initial + `292.7 s` follow-up, `7` G-splits.)*

### Exact Entries in `flagships_zsqrt2_r8.json.gz` (`14 / 18` flagship configs)
- **`empty_W` (`9`):** `sqrt2_real_ext_m6_r5_4of729` (`46` cuts), `sqrt2_real_ext_m5_r5_7of243` (`36`), `sqrt2_real_ext_m7_r5_6of2187` (`36`), `ck31_m5_top_uncov` (`36`), `ck31_m6_top_uncov` (`48`), `ck31_m7_top_uncov` (`52`), `yuoh25_m5_top_uncov` (`21`), `yuoh25_m6_top_uncov` (`24`), `yuoh25_m7_top_uncov` (`36`).
- **Root `(K+1)`-`clique` (`5`):** `real5x11_alice5_m5` (`m = 5, K = 8`, `36` pairs, `160` cuts), `peres33_m6_live_2_3_5_6_8_9` (`m = 6, K = 7`, `28` pairs, `161` cuts), `peres33_m7_live_0_2_3_5_6_8_9` (`21` pairs, `160` cuts), `peres33_m7_live_1_2_3_5_6_8_9` (`21` pairs, `162` cuts), `peres33_m7_live_2_3_5_6_8_9_10` (`21` pairs, `161` cuts).
- *Unresolved under timeout (`4`, all live wide-`W` configs excluded numerically at `I_3/3` and `10–12` extreme non-max states):* `peres33_m7_live_0_10_11_12_13_14_15` (`220.6 s`), `sqrt2_real_ext_m6_live_2_19_34_35_36_37` (`160.2 s`), `real2_m6_live_6_7_22_23_24_25` (`160.8 s`, closed `1` leaf at `d = 4, span = 0.0118`), `real2_m7_live_1_9_12_22_23_24_25` (`181.5 s`).

### Trusted Standalone Stdlib Verifiers (`5` scripts, `161 / 161` hostile negative controls rejected)
All `5` scripts import **strictly Python 3.9 stdlib** (AST-verified, zero repo/third-party imports), share zero code between primary and independent pairs, refuse `-O` and `PYTHONOPTIMIZE=1` (`10/10` CLI checks in `verify_all.sh`), reject duplicate JSON keys and `NaN`/`Infinity`, enforce strict `type(x) is int`, and check `K == 44 // m` (`4 <= m <= 11`):

1. [`verify_zsqrt3_r8.py`](verify_zsqrt3_r8.py) (`53,094 B`) — Primary `Z[sqrt(-3)]` Sylvester verifier + **`99 / 99`** hostile & boundary negative controls (`--selftest`).
2. [`independent_verify_zsqrt3_zw_r8.py`](independent_verify_zsqrt3_zw_r8.py) (`29,724 B`) — Independent `Z[omega]/Q(omega)` `LDL^\dagger` verifier.
3. [`verify_zsqrt2_r8.py`](verify_zsqrt2_r8.py) (`36,720 B`) — Primary `Z[sqrt(2)]` Sylvester verifier (`need_lines=False` for `empty_W`, full line/plane geometry for `clique`/`tree`) + **`48 / 48`** hostile & Pell/Sylvester boundary negative controls (`--selftest`).
4. [`independent_verify_zsqrt2_r8.py`](independent_verify_zsqrt2_r8.py) (`20,387 B`) — Independent `Z[sqrt(2)]` verifier with reversed-axis plane bases, both fraction-free `3 x 3` Bareiss (zero-remainder) and reverse `Fraction` `LDL^T`, and Kuhn augmenting-path matching.
5. [`verify_receipts_r8.py`](verify_receipts_r8.py) (`43,925 B`) — Exact `Q(sqrt(2))` verifier for `certs/peres33_7x7_real_game_r8.json` (forward `2,187`, reversed `2,916`, exact classical max `48/49`, **`14 / 14`** hostile negative controls), exact `G432[216]` equivalence of the `F7` raw alarm, `mu_cut` AST/line-order check, row-by-row JSON/JSONL audit, exact `O(3,Z)` and `Stab(Titov-12)` orbit accounting, and live drift check against [`results/reconciliation_r8.json`](results/reconciliation_r8.json).

---

## 5. One-Command Sandboxed Replay

```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/hunt_alg_povm && bash verify_all.sh
```

Verifies `SHA256SUMS`, `-O` / `PYTHONOPTIMIZE=1` rejection on all `5/5` scripts, both `Z[sqrt(-3)]` and `Z[sqrt(2)]` dual exact verifier pairs with `--selftest`, the exact `Peres-33 7 x 7 = 49` game witness, and full receipt reconciliation in **`< 15 s`** inside the sandbox (budget: `180 s`).

---

## 6. Open Follow-Up Targets

1. **All-state exact `Z[sqrt(2)]` certificate for `Peres-33 p7`** (`[0,10,11,12,13,14,15]`, `m = 7, K = 6`): closing this single `sz = 1` orbit with a dedicated `fourier7`-style branch-and-bound + dual-pool solver turns `Peres-33` into `1,278 / 1,278` (`100.0%` = `23,816 / 23,816`) **and** proves a two-sided exact theorem `min(Peres-33 p7) = 7` (`7 x 7 = 49`) over all complex states and all finite complex POVMs.
2. **Exact all-state `Z[sqrt(2)]` proof that `W(Peres-33 [2,3,5,6,8,9]) = {I_3/3}`:** turning the `<= 1e-9` numerical pinning into a 6-basis real self-test certificate for the maximally entangled qutrit marginal.
3. **Exact all-state certs for `mubf6_75_m7` (`Z[sqrt(-3)]`) and the remaining 3 live real wide-`W` flagships** (`sqrt2_real_ext m = 6`, `real2 m = 6, 7`), plus exhaustive `YuOh_13_step1` (`1,131` `empty_W` orbits over `Z`).
4. **Offline untrusted builders archived in this directory:** `povm_core_r8.py`, `run_controls_r8.py`, `hunt_p12_real_ks_r8.py`, `hunt_p345_fourier_cyclo_hyb_r8.py`, `inspect_peres7_and_disjoint_r8.py`, `escalate_and_peres_r8.py`, `resolve_4_peres_ext_r8.py`, `finish_p7k_at_I_r8.py`, `certify_flagships_r8.py`, `certify_4_live_z2_r8.py`, `certify_mubf6_75_r8.py`.
