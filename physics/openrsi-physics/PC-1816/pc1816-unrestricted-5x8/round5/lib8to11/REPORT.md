# PC-1816 Round 5 Report — `lib8to11`

**Scope & Status:** Fixed-larger-party (`m = 7..11`) two-qutrit zero-error nonlocality certification, non-maximal shared-state (`G ≠ I/3`) scanning, and hybrid projective + non-projective POVM library screening inside `round5/lib8to11/`.
**Bottom line (`literature` / `negative search`):** No zero-error two-qutrit game with setting product `≤ 44` was found. The record `5 × 9 = 45` (Cabello et al.; real `5 × 11 = 55` in `followup/`) remains unbeaten, and the global minimum over arbitrary unrestricted POVMs and arbitrary shared two-qutrit states remains **OPEN**.

**Claim labels used throughout:**
- **`exact`**: Machine-checked in exact integer / algebraic arithmetic (`ℤ[√-3]` Sylvester and independently `ℤ[ω]`/`ℚ(ω)` Hermitian `LDLᵀ`, zero floating-point operations in verification) over **all** shared two-qutrit states `ρ` (pure or mixed, including rank-deficient marginals `G = ρ_A ⪰ 0, Tr G = 1`) and **all** finite complex opposing POVMs `{E_{y,b}}`.
- **`numerical`**: Floating-point solver receipts (Clarabel SOCP, HiGHS LP, exact-order branch-and-bound pricing with `run_cg_rigorous`), clearly stating whether the word set is complete (`comp=True`) or a sampled inner/outer subset (`comp=False`).
- **`negative search`**: Absence of a `< 45` witness inside a stated finite family/sampling protocol; does not rule out games outside that scope.
- **`literature`**: Known published or prior-round baseline (`round3/`'s 92 exact all-state Cabello-9 superset certificates, Titov's `4 × 12` Hesse game, `followup/`'s real `5 × 11` game).

---

## 1. Convention & Exact Verification Model (`exact`)

For any fixed party `A` of `m` measurements `{M_x}_{x=1}^m` (each with finite rank-1 ray outcomes `a_{x,o} ∈ ℂ³ \ {0}` and positive weights summing to `I_3`) and any opposing `K` arbitrary finite complex POVMs `{E_{y,b}}` acting on a shared two-qutrit state `ρ ⪰ 0` (`Tr ρ = 1`), define the steered subnormalized states
`F_{y,b} = Tr_B((I ⊗ E_{y,b}) ρ) ⪰ 0`, summing to `G = ρ_A ⪰ 0` (`Tr G = 1`) for every `y ∈ [K]`.
Then `P(o, b | x, y) = Tr((w_{x,o} |a_{x,o}⟩⟨a_{x,o}|) F_{y,b}) = 0 ⟺ a_{x,o}† F_{y,b} a_{x,o} = 0` **without requiring conjugation invariance** (no transpose needed on `A`).

Let `W(A)` be the convex set of marginal states `G ⪰ 0, Tr G = 1` such that every classical assignment word `w : [m] → O_x` admits a PSD decomposition `G = ∑_b F_b` where each `F_b` is supported on `a_{x, w(x)}^⊥` for some `x ∈ [m]`. Every `G ∈ W(A)` admits exact dual cuts `(w, H)` with `H ∈ ℍ₃(ℤ[√-3])` PSD on every plane `a_{x, w(x)}^⊥` (`Tr(H G) ≥ 0`). Antiunitary symmetries `r ↦ U r*` in `G432` (`|G432| = 432`) act via `F ↦ U F* U†`, preserving Hermitian PSDness. Three exact certificate tiers are emitted:
1. **`empty_W`** (`exact`, excludes **all** finite `K` and **all** states): finite list `{(w_j, H_j)}` with `-∑_j H_j ≻ 0`.
2. **`clique`** (`exact`, proves `min ≥ K + 1` for all states): `K + 1` distinct words whose `K(K+1)/2` pairwise generator intersections are each ruled out over `W(A)` (plus optional exact stabilizer Voronoi cuts `4F - 4 g⁻¹·F = div · H`, `div ∈ ℤ_{>0}`, `g ∈ Stab(A)`).
3. **`tree`** (`exact`, proves `min ≥ K + 1` for all states): disjoint `K`-partition `B`/`F`/`P` refutation tree over a finite word set `S`, each `P`-leaf referencing a dual tuple certificate `(masks, Hs, cuts)` with `-∑ H_i - ∑ c_j H_{cut,j} ≻ 0`.

**Downward monotonicity (`exact`):** If `A ⊆ B`, restricting a `B`-word to `A` shrinks the union of orthogonal planes, so `W(A) ⊆ W(B)` and `min(B) ≤ min(A)`. Contrapositively, both `W(B) = ∅ ⟹ W(A) = ∅` and `min(B) ≥ K + 1 ⟹ min(A) ≥ K + 1` propagate **downward** (`11 → 10 → 9 → 8 → 7`).

**Dual independent verifiers (stock Python 3.9.6 stdlib only, zero repo imports, `-O` rejected, sandboxed):**
- **Primary:** [verify_e57_allstate_zsqrt3.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/lib8to11/verify_e57_allstate_zsqrt3.py) — exact `ℤ[√-3]` arithmetic, precomputed 9-integer quadratic/bilinear plane forms, exact Sylvester principal minors, exact `ℚ(√-3)` Titov-12 completeness (`∑ w |a⟩⟨a| = I_3`), exact `G432` (`432`) & `Stab(Titov-12)` (`108`) orbit checks, strict rejection of `None`/`bool`/`float`/unknown keys/non-stabilizer `g`, and **`--selftest` (`34/34` hostile & boundary negative controls rejected)**.
- **Independent zero-shared-import verifier:** [independent_verify_zw.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/lib8to11/independent_verify_zw.py) — Eisenstein ring `ℤ[ω]` and field `ℚ(ω)` (`p + q√-3 = (p+q) + 2q ω`), explicit `3×3` matrix algebra, pivot-elimination plane bases, explicit `U† F U` conjugation for Voronoi cuts, and **exact `ℚ(ω)` Hermitian `LDLᵀ` pivot checks** (with built-in singular boundary assertions).
- **Reconciler:** [reconcile_results.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/lib8to11/reconcile_results.py) — independent `E57`/`Titov-12` group builder verifying exact orbit sums against `C(22, m)`, disjointness from `round3/`, exact downward monotonicity, and JSON receipt cross-checks against [reconciliation_summary.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/lib8to11/results/reconciliation_summary.json).

---

## 2. Exact All-State Certificate Bundles (`exact`)

All **21 rays** of Titov's 12 four-outcome Hesse POVMs lie inside `E57`'s 57 rays (`489` global special lines total; Hesse 4 MUBs = bases `[0, 10, 12, 14]`), so one unified geometry certifies both pure `E57` projective bundles and `E57 + Titov` hybrid bundles. Total compressed storage across all **9 bundles** is **`6,071,175` bytes (`5.79 MiB`)**, covering **`955` direct symmetry orbits** (**`250,816` direct configs**: `798 empty_W + 25 clique + 132 tree`, `66,231` tree nodes; `126` live orbits actively use `654` exact stabilizer Voronoi cuts).

| Bundle (`certs/`) | `m` | `K` | Direct Orbits | Direct Configs | `empty_W` | `clique` | `tree` | Tree Nodes | Exact `gz` Bytes | `ℤ[√-3]` s | `ℤ[ω]` `LDLᵀ` s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `e57_m8_emptyW.json.gz` | 8 | 5 | 554 | 174,747 | 554 | 0 | 0 | 0 | 133,205 | 0.152 | 0.43 |
| `e57_m8_live_exact.json.gz` | 8 | 5 | 86 | 15,057 | 0 | 12 | 74 | 35,705 | 3,268,112 | 1.019 | 3.37 |
| `e57_m9_emptyW.json.gz` | 9 | 4 | 44 | 12,564 | 44 | 0 | 0 | 0 | 15,214 | 0.014 | 0.06 |
| `e57_m9_live_exact.json.gz` | 9 | 4 | 8 | 1,584 | 0 | 1 | 7 | 1,115 | 134,303 | 0.043 | 0.13 |
| `e57_m10_emptyW.json.gz` | 10 | 4 | 75 | 26,190 | 75 | 0 | 0 | 0 | 23,501 | 0.026 | 0.08 |
| `e57_m10_live_exact.json.gz` | 10 | 4 | 32 | 10,056 | 0 | 0 | 32 | 14,769 | 1,383,403 | 0.425 | 1.28 |
| `e57_m11_emptyW.json.gz` | 11 | 4 | 15 | 2,934 | 15 | 0 | 0 | 0 | 4,986 | 0.006 | 0.02 |
| `e57_m11_live_exact.json.gz` | 11 | 4 | 9 | 1,206 | 0 | 0 | 9 | 6,596 | 750,264 | 0.245 | 0.76 |
| `hybrid_e57_titov_exact.json.gz` | 9–11 | 4 | 132 | 6,478 | 110 | 12 | 10 | 8,046 | 358,187 | 0.135 | 0.40 |
| **Total (9 bundles)** | — | — | **955** | **250,816** | **798** | **25** | **132** | **66,231** | **6,071,175** | **2.065** (+1.13s geom) | **6.53** (7.64s w/ geom) |

Notable flagship `E57 m=8` certificate: the high-symmetry `orbit_size = 3` configuration `[11, 12, 14, 15, 16, 17, 19, 20]` (numerically `W = {I/3}`) is certified exact all-state `min ≥ 6` as a **zero-branching `6`-clique** (`13` word cuts + `20` exact Voronoi stabilizer cuts) inside `e57_m8_live_exact.json.gz`.

### 2.1 `E57` Projective Exact All-State Monotonicity Coverage (`exact`)

All `round5` `E57` bundles strictly exclude Cabello's nine bases (`[1..9]`, which is `G432`-invariant with orbit size `1`). Below, Round 5 unrelated coverage is separated from `round3/`'s `92` exact all-state Cabello-9 supersets (`1` at `m=9`, `13` at `m=10`, `78` at `m=11`; note dropping one Cabello-9 basis from `round3/`'s `m=11` supersets adds `108` unrelated `m=10` configs).

| `m` | `C(22, m)` | Unrelated Total | Target `T(m)` | Exact `W = ∅` (orbs / cfgs / % unrel.) | Live Direct (cfgs) | **R5-Only Unrel. Exact** (orbs / cfgs / %) | R3 + R5 Total Exact (cfgs / % binom.) |
|---:|---:|---:|---:|---|---:|---|---|
| **7** *(bonus)* | 170,544 | 170,544 | 6 | — / **132,669** / **77.79%** *(mono from `m≥8`)* | 0 | — / **132,669** / **77.79%** | 132,669 / 77.79% |
| **8** | 319,770 | 319,770 | 5 | 554 / **174,747** / **54.65%** | 15,057 | 640 / **189,804** / **59.36%** | 189,804 / 59.36% |
| **9** | 497,420 | 497,419 | 4 | 400 / **132,876** / **26.71%** | 1,584 | 486 / **155,955** / **31.35%** | 155,956 / 31.35% |
| **10** | 646,646 | 646,633 | 4 | 130 / **42,156** / **6.52%** | 10,056 | 190 / **57,612** / **8.91%** | 57,733 / 8.93% |
| **11** | 705,432 | 705,354 | 4 | 15 / **2,934** / **0.42%** | 1,206 | 24 / **4,140** / **0.59%** | 4,218 / 0.60% |
| **Total `m=8..11`** | **2,169,268** | **2,169,176** | — | **1,099 / 352,713 / 16.26%** | **27,903** | **1,340 / 407,511 / 18.79%** | **407,711 / 18.79%** |
| **Total `m=7..11`** | **2,339,812** | **2,339,720** | — | **485,382** | **27,903** | **540,180** | **540,380** |

*(Note on `m=9` direct `empty_W`: `e57_m9_emptyW.json.gz` contains `44` direct certs [`12,564` cfgs], `3` of which were certified in `close_final_tails.py` alongside their `m=10` supersets; union with downward `m=10..11` monotonicity equals `400` distinct orbits = `132,876` configs with zero double counting.)*

### 2.2 Flagship `E57 + Titov` Hybrid Exact All-State Bundle (`exact`)

**`132 / 132` (`100.0%`!)** orbits across all five flagship `E57 + Titov` families (`m = 9, 10, 11`, `K = 4`, exact all-state `min ≥ 5 > 4 = T(m)`) are certified **directly** in `certs/hybrid_e57_titov_exact.json.gz` (`358,187 B` gz, `Stab_{G432}(Titov-12)` of order `108`):
- `10T_plus_1E` (`m=11`): `35 / 35` orbits (`1,452` configs — `27 empty_W + 8 clique`, zero branching)
- `9T_plus_1E` (`m=10`): `87 / 87` orbits (`4,840` configs — `83 empty_W + 4 clique`, zero branching)
- `nine_plus_1T` (`m=10`): `2 / 2` orbits (`12` configs — `2 tree`)
- `nine_plus_2T` (`m=11`): `4 / 4` orbits (`66` configs — `4 tree`, incl. 4th orbit closed via `3` exact Voronoi cuts)
- `8of9_plus_1T` (`m=9`): `4 / 4` orbits (`108` configs — `4 tree`, incl. `[1..8] + T[3]` closed directly in `333` tree nodes)

By **exact downward monotonicity** (`reconcile_results.py`, verified pairwise disjoint):
- **`m=9..11` exact `min ≥ 5`**: **`20,338` distinct mixed-hybrid configs** (`1,518` at `m=11`, `5,446` at `m=10`, `13,374` at `m=9`), plus `286` pure-Titov subsets (`66` `10T` + `220` `9T`) and `1` pure-`E57` Cabello-9 (`20,625` total distinct).
- **`m=8` exact `W = ∅` downward bonus**: **`17,424` distinct mixed-hybrid configs** (`7T + 1E`, no zero-error game for any finite `K`, any state).

---

## 3. Non-Maximal State (`G ≠ I/3`) Classification & Multi-Library Scans (`numerical` / `negative search`)

### 3.1 Complete `E57 m=8..11` `W`-Feasibility Triage (`6,867` unrelated orbits = `2,169,176` configs)

Every `dead_at_I` orbit (`I/3 ∉ W`) was separated into true **`W = ∅` (`exact`)** vs genuine **`W ≠ ∅` with `I/3 ∉ W` (`numerical`, `W_nonempty_missing_I3`)**! Initial Tier 1 sweeps (`e57_m{8,9,10,11}_tier1_class.jsonl`) left `9` `inconclusive_dead_I3` orbits (`2` at `m=11`, `4` at `m=10`, `3` at `m=9`) and `4` unresolved non-maximal witness probes (`1` at `m=8`, `3` at `m=11`). All `13` tail cases were resolved in `e57_m8_lone_nonI3.json` and `tail_resolutions.json` (`close_final_tails.py` / `resolve_tails_and_controls.py`):
- Both `m=11` former inconclusive orbits (`[1,2,3,4,6,7,8,10,11,13,16]`, `sz=432`, and `[1,2,3,7,8,9,10,11,13,16,17]`, `sz=72`) resolved to `W_nonempty_missing_I3`, **both `excluded_clique`** at verified witness `G ∈ W`.
- All `4` `m=10` and all `3` `m=9` former inconclusive orbits were **certified `exact` `ℤ[√-3]` `empty_W`** (merged into `certs/e57_m{9,10}_emptyW.json.gz`), leaving **`0 / 6,867` inconclusive** across all of `E57 m = 8..11`!
- All `4` former unresolved witness probes resolved: `m=8 [1,4,11,12,13,14,16,17]` → `excluded_clique`; `m=11 [0,2,5,7,10,11,13,14,16,17,18]` → `excluded_clique`; `m=11 [1,3,4,10,11,12,13,14,16,17,18]` and `[2,3,4,7,10,11,13,14,16,17,18]` → `excluded_4part`.
- **Important outer-relaxation catch (`comp=False` vs true `W`):** In `e57_m9_tier1_class.jsonl`, orbit `[1,3,4,7,10,11,13,16,17]` (`sz=432`) had `comp=False` (`1,523` sampled words) and showed a witness in the outer relaxation `W_sub ⊇ W`, **yet its `comp=True` `m=10` superset `[0,1,3,4,7,10,11,13,16,17]` (`7,047` words) was certified `exact` `W = ∅`**. By exact downward monotonicity, `[1,3,4,7,10,11,13,16,17]` therefore has **exact `W = ∅`**, illustrating why `comp=False` `W_nonempty` / `I3_in_W_pool` receipts are strictly outer approximations and never claimed as exact `W ≠ ∅`.

| `m` | Unrel. Orbits | Final Exact `W = ∅` (`exact`) | `W_nonempty_missing_I3` Initial → Final (`numerical`*) | Non-Maximal Witness Probes vs `T(m)` | `I3_in_W_exact` (`comp=True`) | `I3_in_W_pool` (`comp=False`) | Inconclusive |
|---:|---:|---:|---:|---|---:|---:|---:|
| 8 | 1,089 | 554 (174,747) | 109 → 109 (33,192) | **109 / 109 excl.** (34 clique, 75 5-part) | 426 (111,831) | 0 | **0** |
| 9 | 1,598 | 400 (132,876) | 249 → 248† (80,916) | **249 / 249 excl.** (38 clique, 211 4-part) | 491 (133,881) | 459 (149,746) | **0** |
| 10 | 2,012 | 130 (42,156) | 313 → 313 (106,290) | **313 / 313 excl.** (21 clique, 292 4-part) | 298 (90,165) | 1,271 (408,022) | **0** |
| 11 | 2,168 | 15 (2,934) | 191 → 193 (63,810) | **193 / 193 excl.** (4 clique, 189 4-part) | 89 (18,954) | 1,871 (619,656) | **0** |
| **Total** | **6,867** | **1,099 (352,713)** | **862 → 863†** | **864 / 864 excl. (0 unres.)** | **1,304** | **3,601** | **0** |

*\*For `m=8`, all `1,089/1,089` orbits have `comp=True` (`≤ 6,561` minimal raysets). For `m=9, 10, 11`, `comp=True` holds for `198/249`, `193/313`, and `95/191` (`97/193`) initial `W_nonempty_missing_I3` orbits respectively. †`[1,3,4,7,10,11,13,16,17]` (`sz=432`, `comp=False`) is promoted to exact `W = ∅`.*

### 3.2 Multi-Library Non-Maximal Scan (`results/nonmax_multilib_scan.json`, `numerical`)

Scanned **`52` configs** across `real2`, `u12`, and `gauss2` (all Round 4 `dead_at_I` seeds plus tightest `lb` / near-miss seeds); **`84 / 84` (`100%`)** sampled non-maximal states `G ∈ W` were excluded vs `T(m)` (`0` unresolved):
- **`real2` (`13` configs):** `6 W_nonempty_missing_I3` (out of `7` `dead_at_I`!), `1 W_empty`, `6 W_nonempty`; **`36 / 36` probes excluded** (`9 clique + 27 4-part`).
- **`u12` (`21` configs):** `9 W_empty` (**`9/9` `dead_at_I` numerically empty!**), `12 W_nonempty`; **`36 / 36` probes excluded** (`26 clique + 10 4-part`).
- **`gauss2` (`18` configs):** `14 W_empty` (`12/12` `dead_at_I` + `2` sampled `excluded_lb`!), `4 W_nonempty`; **`12 / 12` probes excluded** (`11 clique + 1 4-part`).

---

## 4. Hybrid Projective + Non-Projective POVM Sweeps (`numerical` / `negative search`)

All three hybrid libraries hit **`0` unresolved** at `G = I/3` (`dead_at_I` strictly means `I/3 ∉ W`, not `W = ∅`, unless certified exact in §2.2):
- **`E57` + Titov-12 Hesse POVMs** ([hybrid_e57_titov.jsonl](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/lib8to11/results/hybrid_e57_titov.jsonl), 20 families, `m = 7..11` covering `6×7`, `5×8`, `4×9`, `4×10`, `4×11`): **`279 / 279` orbits (`12,797` configs), `0` unresolved** (`129 dead_at_I, 109 excluded_clique, 34 excluded_lb, 7 excluded_4part_at_I`). The 5 flagship families (`132` orbits = `6,478` configs) are upgraded to **`exact` all-state** in §2.2.
- **`real2` + `{P9, P10}` exact 8-outcome real POVMs** from `followup/real-analogue-game.json` ([hybrid_real2_povms_final.jsonl](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/lib8to11/results/hybrid_real2_povms_final.jsonl), 6 families across `m = 7, 8, 11`): **`120 / 120` orbits (`523` configs), `0` unresolved** (`56 dead_at_I, 35 excluded_4part_at_I, 16 excluded_5part_at_I, 8 excluded_lb, 5 excluded_6part_at_I`).
  - `r9sub8_1_P9P10` (`m=11`, `T=4`): `23` orbs = `153` cfgs (`16 4-part, 6 lb, 1 dead_at_I`)
  - `r9_1_P9` (`m=11`, `T=4`): `4` orbs = `17` cfgs (`3 4-part, 1 lb`); `r9_1_P10` (`m=11`, `T=4`): `17` direct cfgs (`16 4-part, 1 lb`)
  - `r9sub6_P9P10_m8` (`m=8`, `T=5`): `20` orbs = `84` cfgs (`11 dead_at_I, 9 5-part`); `0_r9sub5_P9P10_m8` (`m=8`, `T=5`): `28` orbs = `126` cfgs (`21 dead_at_I, 7 5-part`)
  - `r9sub5_P9P10_m7` (`m=7`, `T=6`): `28` orbs = `126` cfgs (`23 dead_at_I, 5 6-part`)
- **`u12` cross-copy Titov hybrids** ([hybrid_u12_cross_titov.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/lib8to11/results/hybrid_u12_cross_titov.json), mixing copy `#0` with `diag(1,1,i)`-rotated copies `#1..#3`): **`15 / 15` configs, `0` unresolved** (`9 excluded_4part_at_I, 5 dead_at_I, 1 excluded_clique`). Notably, `id=8, 9` (`10T0 + 1crossT`) and `id=10` (`9T0 + 2crossT`) initially appeared unresolved on low-popcount pure-SIC pools, then resolved instantly (`0.08–0.40 s`) to `dead_at_I` once adversarial 4-Hesse-MUB-evading words were included.

---

## 5. Positive Controls & Round 4 Pricing-Note Fix (`exact` / `numerical`)

Archived in [positive_controls.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/lib8to11/results/positive_controls.json):
1. **Cabello reversed 9 bases (`E57 [1..9]`, complete `729` minimal raysets):** `run_cg_rigorous` recovers exact `LP = 4.0`, `best_lb = 4.0`, and `refute_kpart(K=4)` confirms integral minimum `≥ 5` (`21` words, `55` nodes).
2. **Titov-12 reversed vs Hesse 4 MUBs (`[0, 10, 12, 14]`):** De Morgan check over all `3⁴ = 81` outcome tuples yields **`0` uncovered**, certifying all `4¹² = 16,777,216` words are covered by 4 projective bases.
3. **Titov-11 reversed (`T[0..10]`, drop 1 POVM):** Adversarial Hesse-4-evading pool recovers an explicit **`5`-clique at `G = I/3`** (`best_lb = 5.0`, `5` clique words archived).
4. **Real `5 × 11` reversed (`followup/real-analogue-game.json`, read-only):** Exact integer dot-product De Morgan check over all `3⁵ = 243` Alice outcome tuples yields **`0` uncovered** (all `3⁹ · 8² = 1,259,712` words covered by 5 real bases); against `K = 4` at `I/3`, `k4_refuted_at_I = True` (`18` words, `50` nodes) and `run_cg_rigorous` gives `best_lb = 4.05274489 > 4`.
5. **Round 4 `AUDIT.md` `#17` minor note eliminated:** `e57_exact_core.run_cg_rigorous` strictly applies `mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)` (`mu_cut = 1e-9`) **before** computing `msum = float(mu.sum())`, eliminating any tiny-dual truncation gap in Farley bounds `msum / U` (regression unit test checks source order + synthetic `200,000 × 5e-10` vector: naive `4.0001` vs rigorous `4.0`).

---

## 6. Exact Replay Commands & Integrity

Run inside the sandbox using stock system `python3` (3.9.6, stdlib only, no `-O`):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/lib8to11
bash verify_all.sh
```
`verify_all.sh` executes:
1. `shasum -a 256 -c SHA256SUMS`
2. Fail-closed `python3 -B -O` rejection checks on all three stdlib scripts
3. `python3 -B verify_e57_allstate_zsqrt3.py --selftest certs/*.json.gz` (`9` bundles + `34/34` hostile negative controls)
4. `python3 -B independent_verify_zw.py certs/*.json.gz` (zero-shared-import `ℤ[ω]`/`ℚ(ω)` `LDLᵀ`)
5. `python3 -B reconcile_results.py` (exact orbit sums, monotonicity, and JSON receipt match)

Protected paths verified untouched: `followup/SHA256SUMS`, `round3/SHA256SUMS`, `round4/lib8to11/SHA256SUMS`, `RESULTS.md`, `HANDOFF.md`. Zero files outside `round5/lib8to11/` were modified.
