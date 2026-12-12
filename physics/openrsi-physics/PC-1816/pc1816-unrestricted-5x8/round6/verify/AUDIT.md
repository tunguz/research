# PC-1816 · Round 6 Independent Skeptic Audit (`round6/verify/AUDIT.md`)

**Historical prefix receipts.** The original replay hashes below identify the round as recorded. After the round 12 amendments, the `RESULTS.md` prefix is `[:31876]` = `14e36453f4796d71453e226aa9fdd495e43510dd62383654d6037e19b4b78215`. [Amendment record](../../round12/amendments.json)

**Overall verdict:** **PASS** across all **four** Round 6 tracks (`proj13`, `lib8to11`, `rigidity4`, `rigidity_c2`), after resolving three proof-text/comment items in `round6/rigidity_c2/` (`#49` → `#50`, zero certificate rebuilds). **The global PC-1816 minimum question product remains OPEN** (current record: Cabello's `5 × 9 = 45`, `literature`; real `5 × 11 = 55` in `followup/`; zero `< 45` games found). All protected paths (`followup/`, `nonmax/results/cegar_*.json`, `round3/`, `round4/`, `round5/`, `RESULTS.md`, `HANDOFF.md`) are untouched and verified by SHA-256.

**Round 6 headline exact breakthroughs (independently verified with zero floating-point proof steps):**
1. **`rigidity_c2` — Sharp Theorem C2 (`f_{C2} ≤ 1`, `ε = 0`) in `ℂ³` (`exact`):** Single `S₄`-symmetric homogeneous degree-5 phase-free 4-qubit matrix-SOS certificate (`63,394 B`), valid for all complex phases, all boundary strata, and all finite complex Bob POVMs; yields exact universal two-qutrit `4×B` state bounds `3(Tr G²)² + 3 Tr(G⁴) ≤ 1` (`λ₁ < 0.604458745`, **`λ₃ > 0.029619756`** [`23.75×` R5], `Tr(G²) < 0.471696239`, rank-`≤ 2` `F ≥ 9/8` [`+1/8` margin, `25×` R5]).
2. **`rigidity4` — Full 6D MUB-Triple Completion Uniqueness `Thm C6-U3` (`exact`):** For *any* 3 MUBs `{A₀, A₁, A₂}` in `ℂ³` and **all** `B₃ ∈ U(3)`, `W ≠ ∅ ⇔ B₃ ~ M₃` (with `W = {I₃/3}`), glued directly into the widened 6D Hesse ball `ρ_{B3} = 13/100` (`2.031×` R5, `70.2×` 6D volume), plus widened 24D `ρ_A = 53/1000`, weight-free POVM `δ₀ = 7/4000` (`2.652×` R5, exact `c_split = 27/4`), true `O_Cabello` (`∑ O_{ij}⁴ = 11/9 ≠ 4/3`) 3D/4D, and stretch 5D `R5_zy`.
3. **`proj13` — Complete `R_min(7..13)` & Unconditional `R ≥ 18` (`exact`):** Two-sided exact `R_min(7..13) = 13, 15, 16, 17, 18, 20, 21` identically over `ℝ³` and `ℂ³` (plastic-constant `ℤ[q]/(q⁶+q⁴-1)` witnesses for `k = 11, 13` and 2-ray jump `18 → 20` at `k = 12`), unconditional complete-triple KS/PT bound `R = |A ∪ B*| ≥ 18` (`R = 18` also closed for `D ∈ {1, 3, 4}`; only `D = 2` open), and `12` `distinct_sos` `ℂ³` cores.
4. **`lib8to11` — `+448` New Direct All-State Orbits (`+78,889` Configs, `exact`):** Strictly disjoint from frozen `round3/`, `round4/`, `round5/`; `4` real exact Hermitian halfspace `G`-split trees; `E57 m=8` `743/1,089` (`67.79%`, honest partial: `346` remain `numerical`), `m=9` `43.32%`, `m=10` `14.61%` (`14.63%` w/ R3), `m=11` `0.74%` (incl. unique global-min `excluded_lb = 4.013841`), `E57+Titov` hybrids `275/279` (`98.57%`, `17/20` families `100%`, `54,439` mixed `m=9..11` downward), and `+45` pure-`ℤ` `real2` orbits (`58/80` direct w/ R4, valid over all complex states & POVMs).

**Environment:** Every claimed `exact` verifier and all four zero-shared-import independent audit scripts ran inside the sandbox on stock system `python3 -B` (`Python 3.9.6`, standard library only, assertions enabled, no `-O`, concurrency `≤ 2`). All **`414 / 414` SHA-256** manifest entries verified `OK` (`292/292` frozen prior + `122/122` Round 6). Total negative controls rejected: **`245 / 245` built-in** + **`82 / 82` independent hostile CLI controls** = **`327 / 327`**.

---

## 1. Summary Matrix

| Track | Board Refs | Status | Author Exact Replay (`verify_all.sh`) | Independent Audit Script (zero shared imports) | SHA-256 | Built-in / Extra CLI Neg Ctrls | Defects Found |
|---|---|---|---|---|---|---|---|
| `round6/proj13/` | `#40`, `#44`, `#45` | **PASS** | `184.45 s` (cap `≤ 270 s`) | [`audit_proj13.py`](audit_proj13.py) (`163.40 s`) | `51/51 OK` | `82/82` + `20/20` | `0` (2 minor notes) |
| `round6/lib8to11/` | `#41`, `#54` | **PASS** | `72.51 s` (cap `≤ 180 s`) | [`audit_lib8to11.py`](audit_lib8to11.py) (`57.40 s`) | `35/35 OK` | `82/82` (`62+20`) + `34/34` (`14×2+6`) | `0` (2 minor notes) |
| `round6/rigidity4/` | `#42`, `#46`, `#47` | **PASS** | `51.58 s` (cap `≤ 180 s`) | [`audit_rigidity4.py`](audit_rigidity4.py) (`31.39 s`) | `17/17 OK` | `51/51` (`14+16+21`) + `12/12` | `0` (1 minor note) |
| `round6/rigidity_c2/` | `#39`, `#48`–`#51` | **PASS** (after `#50`) | `15.24 s` (cap `≤ 120 s`) | [`audit_rigidity_c2.py`](audit_rigidity_c2.py) (`13.66 s`) | `19/19 OK` | `30/30` (`28+2`) + `16/16` | **`3` prose/comment resolved** |
| **Total (4 tracks)** | — | **ALL PASS** | **`323.78 s`** (`5m24s` `≤ 15m`) | **`265.85 s`** (`4m26s`; combined `589.63 s` `≤ 15m`) | **`122/122 OK`** (`+292` prior) | **`245/245` + `82/82`** | **`3` resolved, `0` open** |

---

## 2. Disk & Replay Budget Compliance

| Track | Cert Bytes (exact) | Cert MiB | Track Cert Cap | `du -sk` (`du -sh`) | Author Replay | Track Time Cap |
|---|---:|---:|---:|---:|---:|---:|
| `round6/proj13/` | `400,040,926 B` (`400,030,165` `.lrat.gz` + `10,761` `dsos`) | `381.51 MiB` | `≤ 650 MiB` | `397,380 KiB` (`388M`) | `184.45 s` | `≤ 270 s` |
| `round6/lib8to11/` | `41,537,702 B` (10 shards, max `7,731,720 B ≤ 10 MiB`) | `39.61 MiB` | `≤ 250 MiB` | `41,520 KiB` (`41M`) | `72.51 s` | `≤ 180 s` |
| `round6/rigidity4/` | `22,328,388 B` (5 `.json.gz`) | `21.29 MiB` | `≤ 250 MiB` | `22,428 KiB` (`22M`) | `51.58 s` | `≤ 180 s` |
| `round6/rigidity_c2/` | `63,394 B` (1 `.json.gz`) | `0.06 MiB` | `≤ 150 MiB` | `496 KiB` (`496K`) | `15.24 s` | `≤ 120 s` |
| `round6/verify/` | — (4 audit scripts + `AUDIT.md`, `28,951 B`) | — | — | `232K` (`200K` pre-`AUDIT.md`) | `265.85 s` | — |
| **Total `round6/`** | **`463,970,410 B`** | **`442.48 MiB`** | **`≤ 1.5 GiB` (`1,536 MiB`)** | **`451M`** | **`323.78 s`** (`589.63 s` w/ audits) | **`≤ 900 s` (`15 min`)** |

Zero `__pycache__`, `.pyc`, `.pyo`, `.so`, `.dylib`, `.tmp`, or Mach-O binaries exist anywhere under `round6/`. Every standalone verifier rejects both `python3 -O` and `PYTHONOPTIMIZE=1`.

---

## 3. Per-Track Audits & Verified Claim Labels

### 3.1 Track `proj13` (`round6/proj13/`) — **PASS** (`#44`, `#45`)

- **Verified claim labels:**
  - **`exact` (`|Φ₃⟩`, projective-both-sides over `ℂ³`, `R = |A ∪ B*|`, complete-triple KS convention):**
    - **Unconditional bound `R ≥ 18`** (zero distinct-basis assumption; combines trivial `R ∈ {1, 2}`, frozen `round5/proj13/proofs/ks_uncond_R03..R16.json.gz`, and `round6/proj13/proofs/ks_uncond_R17_D{2,3,4}.lrat.gz`).
    - **`R = 18` partial unconditional closure:** `D ∈ {1, 3, 4}` closed; only `D = 2` remains open.
    - **Two-sided exact `R_min(7..13) = 13, 15, 16, 17, 18, 20, 21`** over both `ℝ³` and `ℂ³` (combining frozen R5 LBs for `k = 7..11`, R6 `onb_k12_R19_D2..D9.lrat.gz` & `onb_k13_R20_D2..D9.lrat.gz`, 5 exact `ℤ³` witnesses `k = 7..10, 12`, and 2 exact plastic-constant witnesses `k = 11, 13` in `ℤ[q]/(q⁶+q⁴-1)`). Corollaries for distinct-per-party `5×8` / `6×7` with `d = |A_bases ∩ B*_bases|`: `d = 0 ⇒ R ≥ 21`, `d = 1 ⇒ R ≥ 20`, `d = 2 ⇒ R ≥ 18`, all `d ⇒ R ≥ 18`.
    - **`12` `distinct_sos` strict-distinctness `ℂ³` cores** (`10,761 B`; 4 referenced across `837` LRAT lemmas: `01: 157`, `02: 374`, `04: 231`, `05: 75`).
    - **`22` compact `.lrat.gz` proofs** (`400,030,165 B = 381.50 MiB`, `2,701,405` steps, `7,667` kept lemmas [`2,955` `01col`, `3,875` `4basis`, `837` `dsos`], `2,701,160` deletions).
    - Round 5 fix verified: explicit `Z_M: None` now raises `CertError` on pure-dual cores.
  - **`numerical` / `negative search`:** Budgeted cube-and-conquer CEGAR sweeps (`21` cubes: `5×8` `22/22`, `6×7` `86/86`, `108/108` exact-rejected, `0` LM tested, all `TIME_LIMIT`) and high-`R` algebraic hunts (`15` special-line libraries, `0` games `< 45`).
  - **`literature`:** Cabello `5×9 = 45` (`R = 33`).
- **Independent checks ([`audit_proj13.py`](audit_proj13.py), `163.40 s`, zero shared imports):**
  - `51/51` R6 + `292/292` frozen prior SHA-256 OK; `-O` rejected; clean tree.
  - Full flat-array forward-trail LRAT replay of **all `22/22` `.lrat.gz` proofs** (`139.71 s`), matching step/lemma/deletion counts, `ref_counts_by_core`, and exact `D`-partition completeness (`ks R=17: {2,3,4}`, `ks R=18: {1,3,4}`, `onb (12,19) & (13,20): {2..9}`).
  - Independent `ℤ[i][x]` verification + numerical fuzz + union-find acyclic diagonal `U(3)` phase-gauge forest on all `12/12` `distinct_sos` certs (`0` pairwise iso; `262/262` single-edge drops rejected; `0` injective embeddings into `E57`, `Peres-33`, `CK-31`, `onb_k11_R18`, and the **full 41-edge** `onb_k13_R21`).
  - All `7/7` ONB witnesses verified (`f(0)=-1 < 0 < 1=f(1)`, 90-step rational bisection matching `ρ³ - ρ - 1 = 0`, exact `ℚ[q]` Euclidean `gcd == 1`, `max|⟨u,v⟩|` matched).
  - Exhaustive truth tables for Sinz `atmost`/`atleast` (`n ≤ 7`), `lex_leq_red` (`100` involutions × `64`), `Peres-33`/`CK-31` `01`-uncolorability, plus synthetic `D = 1 (R = 18)` vertex-disjoint-triangle `C₄`-free `deg ≥ 3` positive control passing `ks_uncond_d(18, D=1)`.
  - `20/20` extra hostile CLI controls rejected (including `3/3` real Round 5 pure-dual certs passing when valid and rejecting explicit `Z_M: None` with `CertError`).
  - Row-by-row reconciliation of all `9` archived JSON receipts.
- **Minor precision notes (zero soundness defects):**
  1. `onb_k11_R18` has `0` extra orthogonal pairs, while `onb_k13_R21` has **`2` extra exact non-triangle orthogonal pairs `(6, 20)` and `(17, 19)`** (`41` total exact orthogonal edges vs `39` triangle edges shown in `REPORT.md` Table 1; still exactly `13` triangles; soundness of `onb_k13_R21` and all `12` `distinct_sos` cores is unaffected).
  2. `REPORT.md` already transparently notes the `penrose_40_note` line 2 reference (`217v/72b` R5 vs `181v/588e/60b` R6 `H3_icosa_clos`) and `Zsqrt2_ext_bub` naming (`{0, ±1, ±√2, ±2}³`).

### 3.2 Track `lib8to11` (`round6/lib8to11/`) — **PASS** (`#54`)

- **Verified claim labels:**
  - **`exact` (all pure/mixed two-qutrit states incl. rank-deficient marginals, all arbitrary finite complex opposing POVMs, explicit `K == 44 // m` on every `7 ≤ m ≤ 11` entry, strictly disjoint from `round3/`, `round4/`, `round5/`):**
    - **`10` compressed shards** (`41,537,702 B = 39.6134 MiB`, every shard `≤ 10 MiB`, max `7,731,720 B`): **`448` new direct R6 orbits / `78,889` direct configs** (`27 empty_W`, `59 clique`, `362 tree`), **`359,265` tree nodes**, **`4` real exact tautological Hermitian halfspace `G`-split nodes** (`["G", L_z9, left, right]`, `max_g_depth = 1`, all in `e57_m8_r6_s02.json.gz`: `[1,2,3,5,6,7,10,13]` `43n` `sz=108`, `[1,2,11,12,13,14,16,17]` `577n` `sz=432`, `[1,3,4,5,7,10,11,12]` `358n` `sz=432`, `[1,3,7,10,12,13,14,16]` `270n` `sz=432`).
    - **`E57 m=8` (`K=5, min ≥ 6`):** `+103` live R6 orbits (`+26,955` cfgs) → **`743 / 1,089` orbs (`216,759 / 319,770 = 67.7859%`)**; closes `100%` of `nw=1215` (`5/5`) & `nw=1539` (`3/3`), `87/125` of `nw ≤ 2187`, `15` `nw=3645`, `1` `nw=6561`. Honest partial status: `346` orbits remain `numerical`-only.
    - **`E57 m=11 → 10 → 9` (`K=4, min ≥ 5`, downward cascade):** `m=11` `+5` orbs (`+1,098` cfgs, incl. unique global-min R4 `excluded_lb = 4.013841` orbit `[0,1,2,3,7,8,9,10,12,13,16]`) → `29/2,168` unrel. (`5,238/705,354 = 0.7426%`; `5,316/705,432 = 0.7536%` w/ R3); `m=10` `+105` orbs (`+32,733` cfgs: `86 nonI3 + 19 comp_I3`) → `312/2,012` unrel. (`94,494/646,633 = 14.6132%`; `94,615/646,646 = 14.6317%` w/ R3 & `+1` downward R3 orbit); `m=9` `+47` orbs (`+11,058` cfgs) → `704/1,598` unrel. (`215,487/497,419 = 43.3210%`; `215,488/497,420 = 43.3211%` w/ R3). `m=7` `W = ∅` bonus unchanged (`132,669/170,544 = 77.7917%`).
    - **`E57 + Titov` hybrids (`m=7..11, K=44//m`):** `+143/147` (`+6,205` cfgs) → **`275 / 279` direct orbs (`98.57%`, `12,683/12,797` cfgs, `17/20` families `100%` exact)**; downward mixed `m=9..11` coverage **`54,439`** (`37,515` `m=9`, `13,963` `m=10`, `2,961` `m=11`), cleanly separated from `1` pure-E57 & `286` pure-Titov boundary configs and `W = ∅` mixed bonuses `22,512` (`m=7`) / `17,886` (`m=8`). Only `4` `cab5_plus_*T` orbits (`114` cfgs) remain `numerical`.
    - **`real2` pure-`ℤ` (`m=8..11, K=44//m`, all complex states & POVMs via real-part projection):** `+45` `O(3, ℤ)` orbs (`840` cfgs: `7 empty_W + 38 tree`, `12,681` nodes, `735,776 B` gz) → `58/80` direct w/ R4's `13` indexed `cert_real*.json` (`2` `real9_sub8`, `2` `real9_ext10`, `34` `real10_sub9_ext11`, `7` `ck_m*`). Double-verified by integer Sylvester + `Fraction` `LDLᵀ`.
  - **`numerical` / `negative search`:** Positive controls (`cabello_rev9` `best_lb = 4.0`, `real5x11_rev` sub500 `3.95193978`; plus `exact` `titov_rev12_hesse4_demorgan` `0/81` uncovered tuples) and `nonmax_hunt_r6.json` (`104` configs, `343` verified `G ∈ W` states, `299` non-maximal, `111/111` `e57` non-max excluded, `alarms = 0`; the `2` `e57` `inconclusive_subpool` rows failed only at `G = I₃/3` on the subpool).
- **Author replay (`bash round6/lib8to11/verify_all.sh`, `72.51 s`):** `35/35` SHA-256 OK, `4/4` `-O`/`PYTHONOPTIMIZE=1` rejected, `verify_zsqrt3_r6.py` (`62/62` neg ctrls), `independent_verify_zw_r6.py` (`41.08 s`), `verify_real2_z_r6.py` (`0.40 s`, `20/20` neg ctrls), `reconcile_results_r6.py` (`7.69 s`, exact match).
- **Independent checks ([`audit_lib8to11.py`](audit_lib8to11.py), `57.40 s`, zero shared imports):**
  - `35/35` R6 + `292/292` frozen prior SHA-256 OK; clean tree; AST stdlib-only check + `-O`/`PYTHONOPTIMIZE=1` rejection on all `4/4` scripts; shard/total size caps verified.
  - **3rd independent PD method (`6×6` real symmetric exact integer Bareiss on `[[A, -3B], [3B, 3A]]`):** verified **100% of all `117,724` Hermitian `M` matrices** across all 9 `E57`/hybrid shards (including all `967` `G`-split leaf `M` matrices and `253` Voronoi orbits) + **all `2,302` `real2` `3×3` integer Bareiss** checks strictly PD.
  - Confirmed all `4/4` real `G`-splits have nonzero `ℤ⁹` `L`, exact `-L` right-child sign, full line/plane checks passing, and genuinely reference **both** `+L` and `-L` branches.
  - Independent `G432` (`432`), `Stab(T12)` (`108`), `O(3,ℤ)` (`24`) orbit-size, explicit `K == 44 // m`, strict pairwise disjointness (zero overlap across R6 shards, R5, R4 `real2`, and R3's `92` Cabello-9 supersets), and downward-monotonicity replay matching `reconciliation_summary_r6.json` & `REPORT.md`.
  - Exact independent De Morgan positive control (`titov_rev12` vs Hesse 4-MUB `[0,10,12,14]`: `0/81` uncovered tuples).
  - **`34/34` extra hostile CLI subprocess controls rejected** (`14×2 = 28` on **both** `verify_zsqrt3_r6.py` and `independent_verify_zw_r6.py` mutating a *real* `G`-split cert: `L → -L`, zero `L`, `bool`/`None` `L`, swapped children, duplicated `+L` right branch, `gc ∈ {0, -1, True}`, `K != 44//m`, dup orbit, `float` in `H`, unreferenced prune, bad `orbit_size`; plus `6` on `verify_real2_z_r6.py`).
  - Full row-by-row reconciliation of `reconciliation_summary_r6.json`, `positive_controls_r6.json`, `nonmax_hunt_r6.json` (all `104` configs + per-library nonmax exclusion counts + both `e57` `inconclusive_subpool` rows), `hybrid_e57_titov_r6_p2.jsonl` (`4` remaining `cab5_plus_*T` orbits = `114` cfgs), `E57 m=8` `nw`/`w_class`, `m=10` `86 nonI3 + 19 comp_I3`, and `m=11` global-min `4.013841` against frozen R4 `e57_m11_final.jsonl`.
- **Minor cosmetic notes (zero soundness defects):**
  1. Stale docstring headers referencing `"Round 5"` / `verify_e57_allstate_zsqrt3.py` in `verify_zsqrt3_r6.py:4,41` and `independent_verify_zw.py` in `independent_verify_zw_r6.py:6,19`.
  2. `REPORT.md:87` and `verify_real2_z_r6.py:12` write `(F_{y,b} + F_{y,b}^*)/2` where `^*` denotes entrywise complex conjugation `= F_{y,b}^T` (yielding `Re(F_{y,b})`, matching context `= Re(rho_A)`).

### 3.3 Track `rigidity4` (`round6/rigidity4/`) — **PASS** (`#46`, `#47`)

- **Verified claim labels:**
  - **`exact` (all pure/mixed two-qutrit states incl. rank-deficient marginals, all finite complex Bob POVMs):**
    - **`Thm C6-U3` (landmark 6D MUB-triple completion):** `W(A₀, A₁, A₂, B₃) ≠ ∅ ⇔ B₃ ~ M₃` (`W = {I₃/3}`) for *any* 3 MUBs in `ℂ³` and **all** `B₃ ∈ U(3)`; single nonsingular 6D rational chart, `|Stab| = 108` (`54U + 54A`), `AFFINE-32`/`64` (projection floor slack `+15 > √216` properly outside `_isqrt_ceil`), `X = 24,793`, `H = 663` (all inside `ρ_{B3} = 13/100`), `D = 51,223` (`49,616` unique), `S = 76,678`, `max_d = 35`.
    - **`Thm C5-dSO3` (5D standalone):** `W = ∅` globally (`X = 542`, `H = 0`, `D = 39,026` / `34,588` unique, `S = 39,567`, `max_d = 18`).
    - **Widened local rigidity (`verify_hesse_b3_wide.py` + `cert_b3_g14_sos.json.gz` `19,715 B`):** **`Thm B-R6`** `ρ_{B3} = 13/100 = 0.1300` (`d_{0,B3} = 1059/10000`, `105×105` SOS + deg-6 Sturm over `ℚ`); **`Thm A-R6`** `ρ_A = 53/1000` (`d_{0,A} = 27/1250`, `r_{single,A} = 53/2000`); **`Thm P-R6`** weight-free (`w_min = 0`), all-rank clustered POVM `δ₀ = 7/4000 = 0.00175` (exact `c_split = 27/4`, `96/96` Weyl-block cancellations, monotone box contraction at step `5`, `λ ≤ 0.9551`; fixed-Hesse linear cusp `c_lin = 1/32`, `c_quad = 1.6164`).
    - **`Thm R-Cabello` (true `O_Cabello`, `∑ O_{ij}⁴ == 11/9 ≠ 4/3`) & stretch 5D `Thm R5-zy`:** `W = ∅` globally across all 5 families (`51,295` D-leaves total: `449 + 580 + 2,176 + 18,232 = 21,437` Cabello + `29,858` `R5_zy`; 3-var affine-4 with `+6 > √27` outside `_isqrt_ceil`). Total `D`-leaves across `rigidity4`: `141,544` (`134,901` unique).
  - **`negative search`:** `results/povm_sic_search_r6.json` (`48/48` strict-valid Stinespring restarts, `0` viable, `min τ_lb = 0.058571` in `H3_free9`, Zauner WH-SIC-9 7-pt sweep, 4×WH-SIC-9 `[9,9,9,9]` active-subset LBs, rank-2/3 mixtures incl. `hesse3_plus_rand_partial_rk2_4_x8`), plus `results/mub3_6d_pilot.json` (`24/24` stratified jobs, `0` aborts). Zero unserialized sample vectors.
- **Author replay (`bash round6/rigidity4/verify_all.sh`, `51.58 s`):** `17/17` SHA-256 OK, `3/3` `-O` rejected, `51/51` built-in neg ctrls (`verify_hesse_b3_wide.py` `29.76 s` / `14`, `verify_real_cabello.py` `4.92 s` / `16`, `verify_mub3_global.py` `16.44 s` / `21`).
- **Independent checks ([`audit_rigidity4.py`](audit_rigidity4.py), `31.39 s`, zero shared imports):**
  - `17/17` R6 + `292/292` frozen prior SHA-256 OK; clean tree; `3/3` `-O` rejected; cert cap `21.29 MiB ≤ 250 MiB`.
  - `105×105` SOS Cholesky (`min_piv = 2.222e-2 > 0`), `S₃` `M₄` invariance, `200` Cayley `U₃` 9-term remainders, `P-R6` `den = 10⁹` `cph2` check (`max_ratio = 1.00000266 ≤ 1.00000780`) + `2,000` triples.
  - True `O_Cabello` exact `fourth_mom == 11/9` matched to `followup/real-analogue-game.json`; exact rational volume sums & leaf/cert counts on all `5` real trees (`51,295 D`) + `5×25` direct all-corner PSD + `3,000` random tree walks (`0` `X`-hits).
  - Independent `Stab_108` (`54U + 54A`); `C5_d_SO3` (`39,026 D`, `3,000` walks) & 6D `C6_U3` (`51,223 D`, `663 H`, `24,793 X`): **both** exact `M₃` reps hit `H`-leaves; `3,006` Haar+boundary `U(3)` tree walks (`0` `X`-hits); `25×32` + `25×64` direct all-corner `D`-leaf PSD & `30×64` direct all-corner `H`-leaf `≤ 0.13` ball checks.
  - `12/12` extra hostile CLI subprocess controls rejected (including Round 5 Helmert matrix swap & `ρ = 131/1000`).
  - Full row-by-row JSON reconciliation (`mub3_6d_pilot.json`, `povm_sic_search_r6.json` incl. spot-check of `hesse3_plus_rand_partial_rk2_4_x8`).
- **Minor precision note (zero soundness defect):** In Corollary P-split (`REPORT.md:56`), `1/64 = 0.015625` is the exact leading linear slope at `‖H‖_F = 1` (`c_lin = 1/32` at `‖H₀‖_F = 2`; `‖H_g(U)‖_F = 2 + O(s̃)` adjusts only `O(s̃²)`).

### 3.4 Track `rigidity_c2` (`round6/rigidity_c2/`) — **PASS** (after `#49` → `#50` fixes)

- **Proof-text / comment defects caught in `#49` and verified resolved in `#50` (zero cert rebuilds; `cert_c2_exact_t1.json.gz` & receipts untouched):**
  1. **`REPORT.md:48` (Step 2.2, `M₃ = 0` prose logical gap):** Originally wrote *"Since `d ≥ 0` and `p ∈ [0, 1/8]`, it suffices to show `3q - 2p - 19p² - 8p³ ≥ 0` on the CFS boundary `s₂ = 1 - 2p`."* Dropping `2(1-p)(2+p) d ≥ 0` directly is invalid for `d > 0` (e.g. `r₀₁ = r₀₂ = r₁₂ = 1/10` gives `d = 0.968` and `3q - 2p - 19p² - 8p³ = -1,119,008 / 10⁹ < 0`, while true `2 det > 3.86 > 0`). **Resolved:** replaced with exact entrywise monotonicity scaling `r → r' = λ r` (`λ ≥ 1`, handling `r = 0` separately) to the CFS boundary `s₂' + 2p' = 1` (`d' = 0`), where `0 ≤ |A(r)| ≤ |A(r')|` and `Q^{1/2} > 0` entrywise yield `λ_max(Q^{1/2}|A(r)|Q^{1/2}) ≤ λ_max(Q^{1/2}|A(r')|Q^{1/2}) ≤ 1`, plus explicit Cauchy interlacing note (`m₁, m₂ > 0` and `det ≥ 0 ⇒ PSD`).
  2. **`REPORT.md:41` (matrix congruence typo):** Fixed `A := (D_r P) G₃ (D_r P)` → `A := (D_r P) G₃ (P D_r) = (D_r P) G₃ (D_r P)^T` (`D_r P` is non-symmetric; `|A|` unchanged).
  3. **`REPORT.md:32` & `verify_c2_4outcome.py:389` (6-outcome witness description):** `f_povm[2] = [[1/4,0,-1/4],[0,0,0],[-1/4,0,1/4]]` excludes **both** `ψ₁ = (0,1,0)` and `ψ₃ = (1,-2,1)` (`[[0], [0], [1, 3], [1], [2], [3]]`), not "unique-exclusion" / `# excludes ONLY 1`. **Resolved:** updated prose/comments and added explicit `check_true(excl_sets == [[0], [0], [1, 3], [1], [2], [3]])` showing `f_povm[2]` directly exercises the `k(b) = min{...}` tie-break `{1, 3} → 1`.
- **Verified claim labels:**
  - **`exact` (all complex phases, all boundary strata + interior, all finite complex Bob POVMs, all pure/mixed two-qutrit states incl. rank-deficient marginals):**
    - **Sharp Theorem C2 (`f_{C2} ≤ 1`, `ε = 0`) in `ℂ³`:** Outcome merging (`|B| → 4`), self-contained 3-state CFS & `M₃ = 0` (`≤ 3`-outcome Bob), `rank(Ψ) ≤ 1` impossibility, exact `rank(Ψ) = 2` Naimark lift into `ℂ³` (tight qubit max `= 1`), `u₂ = u₃ = 0` 1-line SOS, `u₀, u₁, u₂ > 0, u₃ = 0` disk convexity, interior Thm U2 Heron-triangle push, Naimark reduction to `H_i(v)` with `v_k = 0` (`v = e_k` → `M_k = 0`, explicit 2-zero check, general `P_i(ε)` continuity limit for `≥ 2` nonzero entries), and `v > 0` single exact `S₄`-symmetric homogeneous degree-5 phase-free 4-qubit PPT matrix-SOS cert (`certs/cert_c2_exact_t1.json.gz`, `63,394 B = 0.0605 MiB`, `40` blocks, total rank `547`, `445` sparse reduced rational corrections, `586`-bit LCM, Gershgorin SOS `max shift = 6` vs `min LDLᵀ pivot = 208,863.45` [`> 34,810×` margin], verified by both Bareiss and `Fraction` `LDLᵀ`, `57,344` exact `ℤ` eqs across all `56` deg-5 monomials, handling arbitrary independent complex 4-cycle phases `φ₀, φ₁, φ₂ ∈ [-π, π]³`).
    - **Universal two-qutrit `4×B` state bounds (`3(Tr G²)² + 3 Tr(G⁴) ≤ 1`):** `λ₁(G) < 120891749/200000000 = 0.604458745` (`s₁ < 0.777469450`), **`λ₃(G) > 7404939/250000000 = 0.029619756`** (`s₃ > 0.172103910`, `23.75×` R5), `Tr(G²) < 471696239/1000000000 = 0.471696239`, rank-`≤ 2` `F ≥ 9/8` (`+1/8` margin, `25×` R5); intersects R5 Thm S2 to `λ₃ ∈ (0.029619756, 0.261204)` (`> 11.33%` of `[0, 0.261204]` trimmed); 3 explicit separating witnesses (`λ₁ = 0.62, 0.64`; `λ₃ = 0.02`).
    - **Positive controls:** `ℂ³` `f_{C2} = 1` witnesses (`(|0⟩,|0⟩,|1⟩,|1⟩)` and `((0,1,1),(1,0,1),(1,1,0),(1,1,1))`), `ℂ⁴` `f_{C2} = 32/27` (`+5/27 > 0`), `ℂ³` tetrahedron `pure28 = exact31 = 0`, `ℂ⁴` ONB separation, exact counterexamples to `m_32`, `m_312`, `3sp2+2sab+sr2-5`, `4sp2+sr2+2t3-6`, `2sp2+sr2+t3-4`.
  - **`numerical`:** `results/stretch_and_search_r6.json` (`13` multi-start complex BFGS candidate audits + qubit & `u₃ = 0` boundary audits; supplemental float fuzz in `verify_c2_4outcome.py` clearly labeled & separated).
- **Post-patch author replay (`bash round6/rigidity_c2/verify_all.sh`, `15.24 s`):** `19/19` SHA-256 OK, `-O` & `PYTHONOPTIMIZE=1` rejected, `30/30` built-in neg ctrls (`28` active rejections + `2` algebraic checks), archived receipt exact match.
- **Independent checks ([`audit_rigidity_c2.py`](audit_rigidity_c2.py), `13.66 s`, zero shared imports):**
  - `19/19` R6 + `292/292` frozen prior SHA-256 OK; clean tree; AST stdlib-only check; `-O`/`PYTHONOPTIMIZE=1` rejected; cert `63,394 B`.
  - **Independent reverse-ordered exact `Fraction` `LDLᵀ`** on all `40/40` shifted blocks (`min rev pivot = 554,136.48 > 0`) + **direct unshifted `Fraction` `LDLᵀ`** on `15/40` blocks (`blk_lcm ≤ 2⁶⁴`) + both sharp and full Gershgorin shift slacks verified `≥ 0`.
  - **Independent combinatorial `S₄` cycle map** + **unified `586`-bit LCM exact `ℤ` replay** of all **`57,344 / 57,344`** degree-5 equations.
  - **`2 × 960 = 1,920` direct exact `ℚ(i)` block evaluations** on random Gaussian-rational `(x, z₀..z₃)` & rational-circle phases `e^{i φ_r}`, confirming every single block form `≥ 0` over exact `ℚ` and summing identically to `24 D (∑ w) (∏ ‖a_i‖² - (a²+b²+c²) - ∑_r Re(e^{i φ_r} cyc_r))`.
  - 6-outcome exclusion sets `[[0],[0],[1,3],[1],[2],[3]]`, `1,000` CFS `M₃ = 0` points (plus explicit check of the `#49` `r = 1/10` counterexample to dropping `d`), explicit Hesse 4-MUB `81/81` words (`f_{C2} = 2/3`), explicit `ℤ[ω]` regular tetrahedron POVM completeness & exclusion, `ℂ⁴` `32/27`, and **`2,500` adversarial complex 4-tuples** across all strata (`v > 0`, `v` 1/2/3 zeros + `P_i(ε)`, non-rank-1 `4..8`-outcome whitened POVMs, rank-2 qubit, coplanar `u₃ = 0` & `u₂ = u₃ = 0`; `max f_{C2} = 0.981389 ≤ 1`).
  - Independent exact rational state-bound brackets + `5,000` simplex point checks.
  - `16/16` extra hostile CLI subprocess controls rejected (raw duplicate JSON key, `NaN`, `Infinity`, `None`, `bool` in `K_int`/`g_monom`/`W_corr_frac`, `degree = 4`, `s4_group_order = 12`, **relaxed bound `1001/1000`**, zero corr num, extra block/slot key, negative `g_monom`, `W - 1` diagonal identity tamper, truncated gzip).
  - Full row-by-row JSON reconciliation of `c2_exact_bounds_r6.json` and `stretch_and_search_r6.json`.

---

## 4. Protected-Path Integrity (`292 / 292` Frozen SHA-256 + Standalone Files)

| Path | Entries / Bytes | Status |
|---|---:|---|
| `followup/SHA256SUMS` | `12 / 12` | **OK** (untouched) |
| `round3/SHA256SUMS` | `8 / 8` | **OK** (untouched) |
| `round4/{proj13,lib8to11,rigidity4}/SHA256SUMS` | `111 + 37 + 13 = 161 / 161` | **OK** (untouched) |
| `round5/{proj13,lib8to11,rigidity4}/SHA256SUMS` | `49 + 46 + 16 = 111 / 111` | **OK** (untouched) |
| `round6/{proj13,lib8to11,rigidity4,rigidity_c2}/SHA256SUMS` | `51 + 35 + 17 + 19 = 122 / 122` | **OK** |
| `RESULTS.md` | `31,876 B` pre-integration (`L1–L190` SHA-256 `b01f653a00707bf9...`) | **OK** (`L1–L190` byte-for-byte untouched; `## 8` appended post-audit) |
| `HANDOFF.md` | `27,349 B` (`bb04a38d06e5473b...`) | **OK** (untouched) |
| `nonmax/results/cegar_B8_state.json` | `ba5c1bd4f80be4be...` | **OK** (untouched) |
| `nonmax/results/cegar_P4B11_state.json` | `4cef8b121959fcce...` | **OK** (untouched) |

---

## 5. Remaining Global Open Items

1. **Global PC-1816 minimum product (`< 45`, e.g., `5×8 = 40`, `6×7 = 42`, `4×10 = 40`, `4×11 = 44`):** **OPEN** (current record: Cabello `5×9 = 45`, `literature`; real `5×11 = 55`).
2. **Projective `|Φ₃⟩` KS/PT (`proj13`):** `R = 18` `D = 2` unconditional case remains open (`D ∈ {1, 3, 4}` closed); budgeted `5×8` and `6×7` CEGAR sweeps remain open (`TIME_LIMIT`).
3. **Fixed-library all-state (`lib8to11`):** `346 / 1,089` `E57 m=8` orbits (`10` `nw=2025`, `28` `nw=2187`, `159` `nw=3645`, `149` `nw=6561`), `894` `E57 m=9`, `1,700` `E57 m=10` (`1,699` w/ R3 down), `2,139` `E57 m=11`, `4 / 279` `cab5_plus_*T` hybrids, and `22 / 80` indexed `real2` orbits remain `numerical`-only.
4. **Global `4×B` rigidity (`rigidity4`):** Full `18D` projective quadruple uniqueness and global non-projective `4×B` uniqueness beyond the local `δ₀ = 7/4000` ball remain open; single-shared-ray `λ₃` window `(0.029619756, 0.261204)` remains open.
5. **Multilinear & degree-2 4-state stretch inequalities (`rigidity_c2`):** `2 sp2 + sr2 ≤ 4`, `6 sp2 + sr2 + 2 t3_re ≤ 8`, `simple`, `pure28`, and `exact31` remain `numerical` (exact certs deferred).

---

## 6. One-Command Exact Replay Commands (Stock Python 3.9.6 Stdlib)

```bash
ROOT=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8
# Author track verifiers (~324 s total):
(cd "$ROOT/round6/proj13"      && bash verify_all.sh)
(cd "$ROOT/round6/lib8to11"    && bash verify_all.sh)
(cd "$ROOT/round6/rigidity4"   && bash verify_all.sh)
(cd "$ROOT/round6/rigidity_c2" && bash verify_all.sh)
# Independent zero-shared-import audits (~266 s total):
python3 -B "$ROOT/round6/verify/audit_proj13.py"
python3 -B "$ROOT/round6/verify/audit_lib8to11.py"
python3 -B "$ROOT/round6/verify/audit_rigidity4.py"
python3 -B "$ROOT/round6/verify/audit_rigidity_c2.py"
```
