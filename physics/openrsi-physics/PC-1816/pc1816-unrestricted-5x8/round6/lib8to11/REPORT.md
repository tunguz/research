# PC-1816 Round 6 Report — Track `lib8to11`

**Scope:** Fixed-larger-party (`m = 7..11`) exact all-state lower bounds against `K = T(m) = floor(44/m)` arbitrary finite complex opposing POVMs over **all** shared two-qutrit states (pure or mixed, including rank-deficient marginals), plus targeted rigorous non-maximal (`G != I_3/3`) `< 45` search.

**Global status:** The global two-qutrit minimum product remains **OPEN** at `5 x 9 = 45` (`literature`: Cabello's `5x9`; no `< 45` game found).

**Claim labels:** Every result below is labeled `exact` (verified with zero floats by stock sandboxed Python 3.9.6 stdlib scripts using integer/rational arithmetic), `numerical` (floating-point Clarabel/HiGHS optimization with explicit convergence statuses), `negative search` (targeted finite-sample search with zero `< 45` hits), or `literature`.

---

## 1. Executive Summary & Round 5 → Round 6 Gains

All Round 6 certificates are stored in `certs/*.json.gz` (**10 shards**, every shard strictly `<= 10 MiB`, max shard `7,731,720 B`, total **`41,537,702 B = 39.6134 MiB` <= `250 MiB` cap**) and are **strictly disjoint** from frozen `round3/` (92 Cabello-9 supersets), `round4/lib8to11/certs/` (13 indexed `real2` certs + `cert_rev_real5x11.json`), and `round5/lib8to11/certs/` (zero double-counting, verified by `reconcile_results_r6.py`). Every entry explicitly enforces `K == T(m) == 44 // m` for `7 <= m <= 11`.

**Round 6 new direct exact output (`exact`):** **`448` orbits / `78,889` configurations**, `359,265` tree nodes, **`4` exact Hermitian halfspace `G`-split nodes** (`["G", L_z9, left, right]`, `max_g_depth = 1`), zero overlap with prior rounds.

| Family / Setting Count | `K = T(m)` | Round 5 Exact Baseline | Round 6 New Direct (`exact`) | Cumulative Exact (Disjoint Union + Downward Monotonicity) | Status / Label |
| --- | :---: | --- | --- | --- | --- |
| `E57` `m = 7` (`W = ∅` bonus) | all `K` | `132,669 / 170,544` (`77.7917%`) | `0` (all R6 `E57` live) | `132,669 / 170,544` (`77.7917%`) | `exact` |
| **`E57` `m = 8` (`min >= 6`)** | `5` | `640 / 1,089` orbs (`189,804 / 319,770 = 59.3564%`) | **`+103` orbs (`+26,955` cfgs, `4` `G`-splits)** | **`743 / 1,089` orbs (`216,759 / 319,770 = 67.7859%`)** | `exact` (partial; `346` orbs remain `numerical`) |
| **`E57` `m = 9` (`min >= 5`, unrel.)** | `4` | `486 / 1,598` orbs (`155,955 / 497,419 = 31.3528%`) | **`+47` orbs (`+11,058` cfgs)** | **`704 / 1,598` orbs (`215,487 / 497,419 = 43.3210%`)** | `exact` (`215,488 / 497,420 = 43.3211%` w/ R3) |
| **`E57` `m = 10` (`min >= 5`, unrel.)** | `4` | `190 / 2,012` orbs (`57,612 / 646,633 = 8.9095%`) | **`+105` orbs (`+32,733` cfgs)** | **`312 / 2,012` orbs (`94,494 / 646,633 = 14.6132%`)** | `exact` (`94,615 / 646,646 = 14.6317%` w/ R3; `313` unrel. orbs w/ R3 down) |
| **`E57` `m = 11` (`min >= 5`, unrel.)** | `4` | `24 / 2,168` orbs (`4,140 / 705,354 = 0.5869%`) | **`+5` orbs (`+1,098` cfgs)** | **`29 / 2,168` orbs (`5,238 / 705,354 = 0.7426%`)** | `exact` (`5,316 / 705,432 = 0.7536%` w/ R3) |
| **`E57 + Titov` hybrids (`m = 7..11`)** | `44 // m` | `132 / 279` orbs (`6,478` cfgs; `20,338` mixed `m=9..11`) | **`+143` orbs (`+6,205` cfgs: `20 empty_W`, `59 clique`, `64 tree`)** | **`275 / 279` direct orbs (`98.57%`; `12,683 / 12,797` cfgs; `17 / 20` fams `100%`; `54,439` mixed `m=9..11`)** | `exact` (`4` `cab5_plus_*T` orbs remain `numerical`) |
| **`real2` pure-`Z` (`m = 8..11`)** | `44 // m` | `13` indexed `O(3,Z)` orbs in R4 `cert_real*.json` | **`+45` orbs (`840` `O(3,Z)` cfgs: `7 empty_W`, `38 tree`)** | **`58 / 80` indexed `O(3,Z)` orbits direct (`72.5%`)** | `exact` over **all complex** states & POVMs |

> **Honest status on `#41` targets:** `E57 + Titov` hybrids reached `275 / 279` (`98.57%`, `17/20` families `100%` exact), `real2` pure-`Z` added `+45` direct all-state orbits (`100%` of `real9`, `real9_ext10`, `real9_ext11`, `real9_sub8`, and all `7` `ck_m*` `dead_at_I` seeds), and `E57 m=11` certified an orbit attaining the global minimum `excluded_lb = 4.013841`. However, **full `100%` closure of `E57 m = 8`** (and the `70%` `m=9` / `35%` `m=10` stretch marks) was **not** achieved within Round 6 time and dual-replay limits: `346 / 1,089` `m = 8` orbits remain `numerical`-only (`10` at `nw=2025`, `28` at `nw=2187`, `159` at `nw=3645`, `149` at `nw=6561`), and no `< 45` game was found.

---

## 2. Algorithmic Advances (Offline Generators — Untrusted)

1. **Joint curved-`W` SOCP certification (`joint_certify_bins_curved_W` in `certify_engine_r6.py`):** Diagnosed Round 5's `m = 8..11` stall as Kelley tangent-plane zig-zagging against the smooth curved spectrahedron `W(MC) = cap_w K(w)`. Solving `G in (cap_r C(bins[r])) cap (cap_{w in w_act} K(w)) cap Voronoi cap g_stack` directly inside Clarabel (`~8–35 ms/solve`) finds joint optimal tangent planes in one shot, with inline shallow (`<= 2`-bin) and leaf pruning plus deferred sparse Farkas rounding (`thr_w in (2e-2, 5e-3, 5e-4, 1e-8)`, scales `2^8..2^38`).
2. **Dual-pruned shuffled `W(MC)` active-set builder (`build_tight_W_cuts_r6`):** Round 5's `build_tight_W_cuts_shared` saturated `max_active` with zero-dual slack words and scanned lexicographic `ord_s` blocks (`w[0]=0` for `0..2186` on `nw=6561`). Dropping zero-dual words after every complete 18-direction sweep (never on partial timeout) and shuffling within each rayset-popcount bucket cut `W` outer span by `2–3x` (e.g., `0.42–0.62 -> 0.14–0.23` on `nw=3645/6561`) using only `~17–36` binding facet words.
3. **Exact tautological Hermitian halfspace splitting (`["G", L_z9, left, right]`):** For nonzero `L_z9 in Z^9`, every Hermitian `G` satisfies either `Tr(L G) >= 0` (`left`, appends `+L_z9` to `g_stack`) or `Tr(-L G) >= 0` (`right`, appends `-L_z9`). Leaf prunes `["P", pid, gp]` subtract `sum_{(gi, gc) in gp} gc * g_stack[gi]` (`gc > 0`, distinct `0 <= gi < len(g_stack)`) from `base_M[pid]` before asserting strict positive definiteness. Automatic branch collapse removes any split unreferenced in a child.
4. **Pure-`Z` 9-basis active-word seeding (`sweep_real2_r6.py`):** For `real2` `m = 10, 11` (`3^11 = 177,147` words), intersecting exact minimal raysets and active `W`-support words of the highest-incidence 9-basis subconfiguration (extended across the remaining `m - 9` bases) captures both size-`3..5` off-diagonal cuts and size-`7..9` diagonal-pinning cuts while filtering strictly to minimal raysets (jumping `real2` from `7` to `45` exact R6 orbits).
5. **Verifier optimization (`independent_verify_zw_r6.py`):** Inlined explicit `3x3` Hermitian `Z[omega]` matrix-vector arithmetic (`u^dag M v` with zero precomputed `quad_vec9`, still asserting zero `omega`-imaginary component on every line/plane), added per-orbit `h_ok_mask` line/plane bitmask caching, integer placed-word bitmasks, and kept exact `fractions.Fraction` `L D L^dag` pivot checks over `Q(omega)`.

---

## 3. Exact Certificate Breakdown (`exact`)

All `gz_bytes` below are exact `os.path.getsize` byte counts from `results/reconciliation_summary_r6.json`:

| Shard File (`certs/`) | `m` | `K` | Orbits | Configs | Proof Types | Tree Nodes | `G`-Splits (`max_d`) | Exact `gz_bytes` |
| --- | :---: | :---: | ---: | ---: | --- | ---: | :---: | ---: |
| `e57_m8_r6_s01.json.gz` | 8 | 5 | 41 | 14,310 | `tree: 41` | 87,547 | 0 (`0`) | 7,731,720 |
| `e57_m8_r6_s02.json.gz` | 8 | 5 | 41 | 8,685 | `tree: 41` | 33,267 | **4 (`1`)** | 2,999,649 |
| `e57_m8_r6_s03.json.gz` | 8 | 5 | 21 | 3,960 | `tree: 21` | 29,702 | 0 (`0`) | 3,117,449 |
| `e57_m9_r6_s01.json.gz` | 9 | 4 | 47 | 11,058 | `tree: 47` | 41,172 | 0 (`0`) | 5,938,749 |
| `e57_m10_r6_s01.json.gz` | 10 | 4 | 37 | 10,773 | `tree: 37` | 44,266 | 0 (`0`) | 5,417,542 |
| `e57_m10_r6_s02.json.gz` | 10 | 4 | 38 | 13,374 | `tree: 38` | 36,962 | 0 (`0`) | 5,170,594 |
| `e57_m10_r6_s03.json.gz` | 10 | 4 | 30 | 8,586 | `tree: 30` | 45,911 | 0 (`0`) | 5,928,321 |
| `e57_m11_r6_s01.json.gz` | 11 | 4 | 5 | 1,098 | `tree: 5` | 9,308 | 0 (`0`) | 1,166,953 |
| `hybrid_e57_titov_r6_s01.json.gz` | 7–11 | `44//m` | 143 | 6,205 | `empty_W: 20, clique: 59, tree: 64` | 18,449 | 0 (`0`) | 3,330,949 |
| `real2_r6_s01.json.gz` | 8–11 | `44//m` | 45 | 840 | `empty_W: 7, tree: 38` | 12,681 | 0 (`0`) | 735,776 |
| **Total (`10` shards)** | — | — | **448** | **78,889** | `empty_W: 27, clique: 59, tree: 362` | **359,265** | **4 (`1`)** | **41,537,702** |

### 3.1 `E57` `m = 8` (`K = 5, min >= 6`) Detail (`exact`)
- **By minimal-rayset count `nw` (out of Round 5's `449` remaining live orbits):**
  - `nw = 1215`: **`5 / 5` (`100%`)** closed in R6 (`0` left).
  - `nw = 1539`: **`3 / 3` (`100%`)** closed in R6 (`0` left).
  - `nw = 2025`: **`17 / 27` (`63.0%`)** closed in R6 (`10` left).
  - `nw = 2187`: **`62 / 90` (`68.9%`)** closed in R6 (`28` left). (Combined `nw <= 2187`: **`87 / 125 = 69.6%`** closed in R6.)
  - `nw = 3645`: **`15 / 174`** closed in R6 (`159` left; Round 5 had `0`).
  - `nw = 6561`: **`1 / 150`** closed in R6 (`149` left; Round 5 had `0`).
- **By `w_class`:** `77` `I3_in_W` + `26` `W_nonempty_missing_I3` closed (`274` `I3_in_W` + `72` `W_nonempty_missing_I3` remain).
- **The 4 real exact `["G", L_z9, left, right]` split certificates (`e57_m8_r6_s02.json.gz`, `1,404` configs total):**
  - `[1, 2, 3, 5, 6, 7, 10, 13]` (`orbit_size = 108`, `43` nodes, `nG = 1`)
  - `[1, 2, 11, 12, 13, 14, 16, 17]` (`orbit_size = 432`, `577` nodes, `nG = 1`)
  - `[1, 3, 4, 5, 7, 10, 11, 12]` (`orbit_size = 432`, `358` nodes, `nG = 1`)
  - `[1, 3, 7, 10, 12, 13, 14, 16]` (`orbit_size = 432`, `270` nodes, `nG = 1`)

### 3.2 `E57` `m = 11 -> 10 -> 9` (`K = 4, min >= 5`) Cascade Detail (`exact`)
- **`m = 11` (`+5` direct R6 orbits = `+1,098` configs):** Includes `[0, 1, 2, 3, 7, 8, 9, 10, 12, 13, 16]` (**unique global minimum Round 4 `excluded_lb = 4.013841`** across all `2,168` unrelated `m=11` orbits; next-lowest is `4.016355`), `[0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12]` (`excluded_lb = 4.027682`), `[0, 1, 2, 3, 7, 8, 9, 11, 12, 16, 17]` (`excluded_clique`), `[0, 1, 2, 4, 5, 7, 8, 11, 14, 16, 19]` (`excluded_clique`), and `[0, 1, 3, 4, 5, 7, 8, 10, 12, 13, 16]` (`excluded_4part_at_I`). Alone these `5` orbits cascaded downward to `+17` `m=10` orbits and `+22` `m=9` orbits.
- **`m = 10` (`+105` direct R6 orbits = `+32,733` configs):** Notably, `W_nonempty_missing_I3` (`nonI3`) closed at `57 / 100` (`57.0%`) in Pass 1 plus `29` more in Pass 2 (`86` `nonI3` + `19` `comp_I3`), because excluding `I_3/3` shrinks `W(MC)` tightly. Cumulative `m = 10` rose from `57,612` (`8.9095%`) to **`94,494 / 646,633` (`14.6132%`)** unrelated (`94,615 / 646,646 = 14.6317%` with R3's `13` Cabello-9 supersets + net downward propagation).
- **`m = 9` (`+47` direct R6 orbits = `+11,058` configs):** Combined with downward cascade from `m = 11` and `m = 10`, cumulative `m = 9` rose from `155,955` (`31.3528%`) to **`215,487 / 497,419` (`43.3210%`)** unrelated (`704 / 1,598` orbits; `215,488 / 497,420 = 43.3211%` with R3's Cabello-9).

### 3.3 `E57 + Titov` Hybrids (`m = 7..11`, `K = 44 // m`) Detail (`exact`)
- Closed **`143 / 147` (`97.3%`)** of all remaining Round 5 hybrid orbits (`20 empty_W`, `59 clique`, `64 tree`, `6,205` direct configs, `18,449` nodes, `3,330,949 B` gz).
- Cumulative exact total: **`275 / 279` direct orbits (`98.57%`, `12,683 / 12,797` direct configs)**.
- **`17 / 20` hybrid families are `100%` exact all-state:** `10T_plus_1E` (`35/35`), `4MUB_plus_{3,4,5,6,7}T` (`9/9, 12/12, 12/12, 12/12, 12/12`), `5of9_plus_2T_m7` (`10/10`), `6of9_plus_2T_m8` (`7/7`), `7of9_plus_1T_m8` (`10/10`), `8of9_plus_{1,2,3}T` (`4/4, 12/12, 12/12`), `9T_plus_1E` (`87/87`), `cab5_plus_{3,4}T` (`8/8, 8/8`), `nine_plus_{1,2}T` (`2/2, 4/4`).
- **Downward monotonicity (strictly separating mixed vs pure boundary configs):** **`54,439` distinct mixed hybrid `m = 9..11` configs** (`37,515` at `m=9`, `13,963` at `m=10`, `2,961` at `m=11` — up `2.68x` from Round 5's `20,338`), plus `1` pure-`E57` and `286` pure-Titov boundary configs at `m=9..11`, and exact `W = ∅` mixed bonuses of `22,512` (`m=7`) and `17,886` (`m=8`).
- Only **`4` orbits (`114` configs)** remain `numerical` (logged in `results/hybrid_e57_titov_r6_p2.jsonl`, all containing `cab5 = [0, 10, 13, 18, 21]`): `cab5_plus_2T` (`titov=[6,9]`, `sz=27`, `m=7, K=6`, `leaves_done=3`), `cab5_plus_5T` (`titov=[0,1,2,6,9]`, `sz=27`, `m=10, K=4`, `leaves_done=2`), and two `cab5_plus_6T` (`titov=[0,1,2,6,7,8]`, `sz=6`; `titov=[0,1,2,6,7,9]`, `sz=54`).

### 3.4 `real2` Pure-`Z` All-State Certificates (`exact`, All Complex States & POVMs)
- Soundness over **all complex** two-qutrit states `rho >= 0` and finite complex POVMs `{E_{y,b}}` follows from real-part projection: `R_{y,b} = (F_{y,b} + F_{y,b}^*)/2` (with `F_{y,b} = Tr_B((I x E_{y,b}) rho)`) is real symmetric PSD, `sum_b R_{y,b} = Re(rho_A) = G_R >= 0` (`Tr G_R = 1`), and `a^T F_{y,b} a = 0 <=> a^T R_{y,b} a = 0` for every real ray `a in R^3`.
- Verified over pure `Z^6` by **both** exact integer Sylvester minors **and** exact `fractions.Fraction` `LDL^T` pivots (`verify_real2_z_r6.py`, `20/20` negative controls rejected).
- **`45` new R6 `O(3, Z)` orbits (`840` configs, `7 empty_W + 38 tree`, `12,681` nodes, `735,776 B` gz):**
  - `real9_sub8` (`m=8, K=5`): **`2/2` (`100%`**, `1 empty_W + 1 tree`)
  - `real9_ext10` (`m=10, K=4`): **`2/2` remaining** (`3/3 = 100%` direct with R4 `cert_real9_plus0.json`)
  - `real10_sub9_ext11` (`m=11, K=4`): **`34/53`** (`34 tree`)
  - `ck_m*` (`dead_at_I`, `m=8..11`): **`7/7` (`100%`**, `6 empty_W + 1 tree`: `ck_m8_0147_4p`, `ck_m8_0147_4psym`, `ck_m9_147_6p`, `ck_m10_0147_6p`, `ck_m10_147_7p`, `ck_m11_0147_7p`, `ck_m11_11p`)

---

## 4. Positive Controls & Targeted Non-Maximal (`G != I_3/3`) `< 45` Hunt

- **Positive controls (`results/positive_controls_r6.json`, `numerical`/`exact` De Morgan):**
  - `cabello_rev9` (`idx=[1..9]`, complete `nw=729`): rigorous Farley CG (`mu_cut = 1e-9`) `status="complete"`, `lp_restricted = best_lb = 4.0` (`n_supp = 11`, `n_proj_cols = 13`).
  - `titov_rev12_hesse4_demorgan`: exact check across all `3^4 = 81` 4-MUB outcome tuples (`[0, 10, 12, 14]`), `uncovered_tuples = 0` (`exact_covers_all_4_pow_12_words = true`).
  - `real5x11_rev` (500-word subpool sanity check): `status="complete"`, `best_lb = 3.95193978` (`n_supp = 29`).
- **Non-maximal `< 45` hunt (`results/nonmax_hunt_r6.json`, `negative search`, `alarms = 0`):**
  Probed **`104` configurations**, **`343` verified `G in W(MC)` states** (including **`299` non-maximal states** with `||G - I_3/3||_F > 0.01`), using `filter_seeds=True`, `check_in_W` pre-verification, clique / `K`-partition refutation, and `run_cg_rigorous` on unbiased minimal-rayset pools (`max_exact = 6600`, else `n_pool = 1200` mixing 35% shared-ray and 65% uniform words):
  - `e57` (`36` tightest/stubborn `m=8` orbits, all `36/36` `comp=True`: `nw` distribution `{2025: 2, 2187: 1, 3645: 26, 6561: 7}`): `128` verified states (`111` non-maximal, **`111 / 111` non-maximal excluded!**); `34` `all_states_excluded`, `2` `inconclusive_subpool` (both `nw=6561` and strictly at `G = I_3/3` on the `420`-word CG subpool: `[1,4,10,11,12,13,14,15]` and `[1,4,7,10,11,14,16,19]`, already excluded on full `6,561` words in Round 4 with `lb = 5.0216` and `5.0204`).
  - `gauss2` (`151r, 75b`, `16` configs): `6 W_empty_num`, `9 all_states_excluded`, `1 inconclusive_subpool` (`43` states, `40` non-max, `39` non-max excluded).
  - `u12` (`183r, 67b`, `16` configs): `5 W_empty_num`, `8 all_states_excluded`, `3 inconclusive_subpool` (`48` states, `43` non-max, `43` non-max excluded).
  - `peres33` (`33r, 16b`, `20` configs): `5 W_empty_num`, `6 all_states_excluded`, `9 inconclusive_subpool` (`68` states, `59` non-max, `56` non-max excluded).
  - `u8` (`91r, 13b`, `16` configs): `4 W_empty_num`, `2 all_states_excluded`, `10 inconclusive_subpool` (`56` states, `46` non-max, `35` non-max excluded).
  - **Zero** complete-pool `best_lb <= T(m)` candidates (`alarms = 0`).

---

## 5. Verification & Reproducibility (`round6/lib8to11/`)

All four verification scripts use **stock Python 3.9.6 standard library ONLY** (zero repo or third-party imports, zero floats in proof steps, strict `type(x) is int`, reject `python3 -O` and `PYTHONOPTIMIZE=1`, reject unknown keys / `None` / `bool` / `float` / zero `L` / flipped `G`-split signs / unreferenced prunes / `K != 44 // m`):
- `verify_zsqrt3_r6.py` — primary `Z[sqrt(-3)]` Sylvester-minor verifier (`62/62` hostile & boundary negative controls incl. `G`-split mutations, empty-mask `P` nodes, unreferenced prune, `K != T(m)`).
- `independent_verify_zw_r6.py` — zero-shared-import `Z[omega] / Q(omega)` explicit `3x3` Hermitian matrix & `Fraction` `LDL^T` verifier.
- `verify_real2_z_r6.py` — standalone pure-`Z` `real2` verifier checking **both** exact integer Sylvester minors **and** exact `Fraction` `LDL^T` (`20/20` negative controls).
- `reconcile_results_r6.py` — standalone exact `G432` / `Stab(T12)` / `O(3, Z)` reconciler asserting shard caps (`<= 10 MiB`), total cap (`<= 250 MiB`), `K == 44 // m`, zero overlap with frozen `round3/`, `round4/`, `round5/`, and exact equality with `results/reconciliation_summary_r6.json`.

Offline untrusted generator scripts shipped for reproducibility (never imported by `verify_all.sh`): `certify_engine_r6.py`, `sweep_m8_complete.py`, `sweep_m9to11_cascade.py`, `sweep_hybrids_r6.py`, `sweep_real2_r6.py`, `nonmax_hunt_r6.py`. Completed-pass sweep logs live in `results/*.jsonl` (note: passes stopped early at atomic shard checkpoints—`m=8` Pass 1 [`60` certs], `m=9` Pass 1 [`47` certs], and `m=11` Pass 1 [`5` certs]—wrote their certified entries directly into `certs/*_r6_s*.json.gz` without trailing pass-end `.jsonl` summaries; all `448` exact certs are audited directly from `certs/*.json.gz`).

**Exact sandboxed replay command:**
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/lib8to11 && bash verify_all.sh
```
