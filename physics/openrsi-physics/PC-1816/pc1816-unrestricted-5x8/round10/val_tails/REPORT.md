# Round 10 Line 5 — Valentiner bounds at maximal entanglement, mixed-setting screen, and projective search

## Executive Summary

This directory (`round10/val_tails/`) completes **Round 10 Line 5** for the Valentiner complex qutrit ray/measurement library (`201` rays in `ℤ[ω, φ]^3`: `45` `Val_45` reflection rays forming `30` ONBs and `10` Hesse `9`-SICs; `120` `Val_120` rays forming `40` ONBs partitioned into `10` Hesse-4 MUB copies; `36` `Val_36` rays forming `12` icosahedral `6`-ETFs; `92` settings total, `70` ONBs in `Val_70 = Val_45 ∪ Val_120`).

| Line 5 Deliverable | Scope | Outcome | Claim Label | Primary Artifact / Verifier |
|---|---|---|---|---|
| **Task 1: Close all 33 Round 9 Valentiner tails** | All `33/33` `UNRESOLVED_TIGHT` rows (`m ∈ {9, 10, 11}`, `T = 4`) from frozen `round9/exceptional/results/valentiner_screen_r9.jsonl` | **All 33 trees prove `min_POVM(S, I₃/3) ≥ 5`. The lower bound at other marginals remains open.** | **`[exact]`** over `ℤ[ω, φ]` | [cert_val_33tails_exact_r10.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/certs/cert_val_33tails_exact_r10.json.gz), [val_33tails_summary_r10.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/results/val_33tails_summary_r10.json) |
| **Task 2a: Comprehensive mixed `m = 5, 6, 7` general-POVM screen** | `24,321` unique `S_6`-orbits (incl. **100% of `C(70, 5) = 12,103,014`** `Val_70` `5`-ONB subsets, **100% of `C(30, 6) = 593,775`** `Val_45` `6`-ONB subsets, **100% of `4,719`** `Val_165_KS13` `m = 5, 6, 7` subsets, `Hesse-4/3` ONB & `6`-ETF/`9`-SIC hybrids) at `I_3/3` and non-maximal `G ∈ W_ℂ` | **`24,321 / 24,321` excluded (`0` unresolved, `0` alarms, `0` non-maximal alarms)**; `9/9` live positive/negative controls passed; discovered **`90` `live_nonmax_only` orbits** and **`4` non-Hesse-4 live `Val_70 m = 5` orbits** | **`[numerical]`** / **`[negative search]`** | [val_mixed_m567_r10.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/results/val_mixed_m567_r10.json), [val_mixed_m567_r10.jsonl.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/results/val_mixed_m567_r10.jsonl.gz), [positive_controls_r10.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/results/positive_controls_r10.json) |
| **Task 2b: Standout exact `ℤ[ω, φ]` certificates** | `142` standout orbits: `59/59` `KS13 m = 5` (`100%` of `1,287` subsets), `7/7` live `Val_70 m = 5`, `73/74` `KS13 m = 6`, `4/4` `KS13 m = 7` `hesse4_I` | **`142 / 142` certified** (`128` exact Farkas `empty_W` + `14` exact `(T+1)`-cliques; the `128` empty-set certificates apply at all states and the `14` cliques apply at `I₃/3`) | **`[exact]`** over `ℤ[ω, φ]` | [cert_val_mixed_standout_exact_r10.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/certs/cert_val_mixed_standout_exact_r10.json.gz) |
| **Task 3a: Exact `Val_70` projective exclusion (`m ≤ 6`, `Conv1` & `Conv2`)** | All `C(70, 5) = 12,103,014` and `C(70, 6) = 131,115,985` Alice ONB subsets vs ALL `70` Bob ONBs under both `a^† b = 0` (`Conv1`) and `a^T b = 0` (`Conv2`) | **`0` projective `m × n` games with `min(m, n) ≤ 6` in `Val_70` (`Conv1`)** and **`0` projective `m × n` games (`1 ≤ m, n ≤ 70`) under `Conv2`** (eliminating all `5×8`, `8×5`, `6×7`, `7×6`, `5×9`, `6×8`); live `9×70` and `4×12` controls verified exact | **`[exact]`** over `ℤ[ω, φ]` | [cert_val70_proj_excl_r10.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/certs/cert_val70_proj_excl_r10.json.gz) |
| **Task 3b: Exhaustive `Val_70 m = 7` & `Val_92 m = 5, 6, 7` projective/POVM search** | All `C(70, 7) = 1,198,774,720` `7`-subsets (`131` `orb3` mod `S_6`) against `Val_70` and `Val_92` (`70 ONBs + 12 6-ETFs + 10 9-SICs`) | **`0` hits across all 10 exhaustive sweeps** (`m = 7` max cover `2,179 / 2,187` at `[0, 2, 4, 7, 8, 14, 29]`) | **`[numerical]`** (exhaustive C bitmask) | [val70_proj_search_r10.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/results/val70_proj_search_r10.json) |

The numerical screen found no game below 45. The exact exclusions have the state and measurement scopes listed below.

---

## 1. Exact four-setting exclusion at maximal entanglement for all 33 round-nine tails

### 1.1 Exact All-State Rigidity `W_ℂ(Hesse copy c) = {I_3/3}` for All `10` Copies (`[exact]`)
Every one of the `33` timed-out `UNRESOLVED_TIGHT` orbits in `round9/exceptional/results/valentiner_screen_r9.jsonl` (`m ∈ {9, 10, 11}`, `T(m) = 4`, families `hesse4_plus_v45ks`, `hesse8_plus_c2`, `hesse8_plus_v36`, `hesse8_plus_v45hit`) contains at least one Valentiner Hesse-4 MUB copy inside `Val_120`.
- Inside [cert_val_33tails_exact_r10.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/certs/cert_val_33tails_exact_r10.json.gz), we embed an explicit self-contained `ℤ[ω, φ]` state-rigidity proof on Hesse copy `0` (`Val_70` ONBs `[30, 32, 33, 36]`): `9` traceless `3×3` Hermitian matrices `H_0, ..., H_8` over `ℤ[ω, φ]` (max integer entry `24`) corresponding to `9` Hesse-copy-0 words such that:
  1. `H_k = H_k^†`, `tr(H_k) = 0`, and `H_k|_{r^⊥} ≽ 0` on all `4` planes of its word (`[exact]` over `ℤ[ω, φ]`),
  2. `∑_{k=0}^8 H_k = 0` identically, and
  3. The `9` traceless Hermitian matrices have exact `ℚ(φ)`-rank **`8`** (spanning the full `8`-dimensional space of traceless `3×3` Hermitian matrices).
  Hence any `G ∈ W_ℂ(Hesse copy 0)` satisfies `⟨H_k, G⟩ = 0` for all `k`, forcing `G = I_3/3`.
- Explicit short words in the `5` exact `ℤ[ω, φ]` generators of `S_6` (`4` Valentiner reflections + antiunitary `U_val`, each verified to preserve `a^† b = 0` on all `201` rays and map `sets92` onto itself) map Hesse copy `0` onto Hesse copy `c` for every `c ∈ {0, ..., 9}`. Thus each four-basis Hesse copy has viable set `{I₃/3}`. For an enlarged tuple `S` containing that copy, `W(Hesse) ⊆ W(S)`: a measurement excluding a word on the copy also excludes each extension of the word. The trees below use negative-trace duals and prove the lower bound at `I₃/3`. Extending the all-state argument requires constraints on the enlarged tuple.

### 1.2 Exact `K = 4` Partition Refutation Trees over `ℤ[ω, φ]` (`[exact]`)
For each of the `33` alarms (matched 1-to-1 against frozen `valentiner_screen_r9.jsonl` rows on `r9_row_idx`, `family`, `m`, `target_T = 4`, `orbit_size`, `nr`, `nl`, and `scr_rep`), we exhibit a compact subset `S` of `9 ≤ |S| ≤ 32` Alice words and an exact `K = 4` MRV partition refutation tree:
- Every pruned leaf / failed branch bin `(planes, lines)` is either trivially rank-`≤ 2` infeasible (`planes = 0` and `|lines| ≤ 2`, which cannot contain `I_3` of rank `3`), or points into a deduplicated table of exact `ℤ[ω]` Hermitian separators `hw9 ∈ ℤ^9` with `tr(H) < 0` verified PSD on all planes in `p_mask` and non-negative on all lines in `l_mask_hex` over `ℤ[ω, φ]`, with `(np & ~p_mask) == 0` and `(nl & ~l_mask) == 0`.
- **Totals across all `33 / 33` tails:** `246,775` refutation tree nodes, `87,020` deduplicated exact `ℤ[ω]` separators (`max |hw9| = 6,019`), **all 33 excluded at `I₃/3`**.
- Summary breakdown by Round 9 family (`val_33tails_summary_r10.json`):
  - `hesse8_plus_c2` (`m = 9`: `1` alarm, `15` nodes; `m = 10`: `4` alarms, `1,629–6,055` nodes; `m = 11`: `4` alarms, `3,068–35,404` nodes),
  - `hesse4_plus_v45ks` (`m = 10`: `4` alarms, `1,382–4,119` nodes; `m = 11`: `7` alarms, `363–78,439` nodes),
  - `hesse8_plus_v36` (`m = 10`: `3` alarms, `178–933` nodes; `m = 11`: `3` alarms, `3,331–10,815` nodes),
  - `hesse8_plus_v45hit` (`m = 10`: `3` alarms, `962–3,293` nodes; `m = 11`: `4` alarms, `3,300–16,852` nodes).

---

## 2. Task 2 — Mixed `m = 5, 6, 7` Valentiner Screen & Standout Exact Certificates

### 2.1 Live Positive & Negative Controls (`results/positive_controls_r10.json`, `[numerical]`)
Before screening any Valentiner orbit, our C general-POVM & non-maximal `W_ℂ` engine (`3×3` Hermitian Jacobi + Farkas cutting-plane + 12-direction extreme non-maximal state sampling + `(T+1)`-clique & `K = T` partition CEGAR) passed **`9 / 9`** controls:
- `Cabello 5×9` (`E_{57}`): `live_at_I` (`3` distinct states probed, `max_dist_I = 0.0775`); **excluded at `T = 8`** (`K = 8` CEGAR, `53` nodes) and **NOT excluded at `T = 9`**.
- `Titov 4×12` (`Hesse-4`): `hesse4_exact_I`; **excluded at `T = 11`** (`12`-clique) and **NOT excluded at `T = 12`**.
- `Fourier7 7×7`: `live_at_I` (`5` distinct states probed, `max_dist_I = 0.1601`); **excluded at `T = 6`** (`K = 6` CEGAR, `221` nodes) and **NOT excluded at `T = 7`**.
- `Real 5×11`: `live_at_I` (`10` distinct states probed, `max_dist_I = 0.0474`); **excluded at `T = 8`** (`9`-clique) and **NOT excluded at `T = 11`**.
- `Val_45 [0, 1, 2, 3, 4]` (`m = 5`): **`empty_W`** certified via `14`-cut Farkas certificate (`max_eig = -0.06272`).

### 2.2 Comprehensive Mixed `m = 5, 6, 7` Screen (`24,321` Unique `S_6`-Orbits, `[numerical]` / `[negative search]`)

The 1,766 raw rows labeled `hesse4_exact_I` (abbreviated `hesse4_I` below) each tested one state, `I₃/3`. Hesse containment ensures viability there. The field `excluded_all` summarizes the probed states. The viable set at other marginals remains open for these rows unless a separate all-state certificate applies.
Full receipts live in [val_mixed_m567_r10.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/results/val_mixed_m567_r10.json) and [val_mixed_m567_r10.jsonl.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/results/val_mixed_m567_r10.jsonl.gz):
- **Grand totals (`24,321` unique `S_6`-orbits: `18,267` at `m = 5`, `4,179` at `m = 6`, `1,875` at `m = 7`):**
  - `22,432` `empty_W` (Farkas `∑ λ_k H_k ≺ 0`),
  - `1,766` `hesse4_exact_I`,
  - `33` non-Hesse-4 `live_at_I`,
  - **`90` `live_nonmax_only`** (`I_3/3 ∉ W_ℂ(A)`, yet `W_ℂ(A) ≠ ∅`, `max_dist_I = 0.12596`),
  - **`0 / 24,321` unresolved, `0 / 24,321` alarms, `0` non-maximal alarms!** (`472` live orbits excluded by `(T+1)`-clique, `1,417` by `K = T` CEGAR).
- **Complete Exhaustive `Val_70` `m = 5` Census (`17,964` `S_6`-orbits, Orbit-Stabilizer sum = `12,103,014 == C(70, 5)`):**
  - Across ALL compositions `(5v45: 244, 4v45+1v120: 1,665, 3v45+2v120: 4,660, 2v45+3v120: 6,285, 1v45+4v120: 4,067, 5v120: 1,043)`:
    - `17,957 / 17,964` (`99.96%`) have `W_ℂ = ∅`!
    - `3` contain a Hesse-4 copy (`hesse4_exact_I`: `[0, 30, 32, 33, 36]`, `[0, 38, 39, 53, 69]`, `[30, 31, 32, 33, 36]`),
    - ONLY **`4`** genuinely non-Hesse-4 `5`-ONB orbits in all of `Val_70` are viable: `[0, 6, 11, 43, 49]` (`3v45 + 2v120`), `[0, 30, 35, 58, 59]`, `[0, 31, 32, 43, 44]`, `[0, 36, 37, 48, 49]` (`1v45 + 4v120`) — ALL `4` are `live_at_I` with non-maximal `W_ℂ` (`max_dist_I ≤ 0.0756`), and ALL `7` live orbits are excluded at `I_3/3` and all probed non-maximal states (`0` alarms).
- **Complete `Val_45` `m = 6` Census (`942` `S_6`-orbits = `593,775 == C(30, 6)`):** `930` `empty_W`, `5` `live_at_I`, `7` `live_nonmax_only`, ALL `12` excluded by `8`-cliques (`0` alarms).
- **Complete `Val_165_KS13` `m = 5, 6, 7` Census (`4,719` subsets across `59 + 74 + 74 = 207` `Stab(KS13)`-orbits, `|Stab| = 36`):**
  - `m = 5` (`1,287` subsets, `59` orbits): `58` `empty_W` (`1,278` subsets) + `1` `hesse4_I` (`9` subsets), `0` alarms.
  - `m = 6` (`1,716` subsets, `74` orbits): `70` `empty_W` (`1,665`) + `2` `hesse4_I` (`36`) + `1` `live_at_I` (`6`) + `1` `live_nonmax_only` (`9`), `0` alarms.
  - `m = 7` (`1,716` subsets, `74` orbits): `37` `empty_W` (`858`) + `4` `hesse4_I` (`84`) + `7` `live_at_I` (`132`) + `26` `live_nonmax_only` (`642`), `0` alarms.
- **Additional exhaustive/structured `m = 5, 6, 7` mixed & hybrid families (`0` alarms across all):**
  - `hesse4_plus1_hybrid_m5` (`3` orbits), `hesse4_plus2_onb_m6` (`41`), `hesse4_plus2_hybrid_m6` (`38`), `hesse4_plus3_onb_m7` (`690`), `hesse4_plus3_hybrid_m7` (`991`),
  - `hesse3_plus2_hybrid_m5` (`146`), `hesse3_plus3_onb_m6` (`2,793`), `hesse3_plus3_v45_m6` (`276`),
  - `multi_hesse_m6` (`168`), `multi_hesse_m7` (`149`), `etf1_plus4_touch_m5` (`104`), `etf1_plus5_touch_m6` (`298`), `sic1_plus4_touch_m5` (`58`).

### 2.3 Standout Exact `ℤ[ω, φ]` Certificates ([cert_val_mixed_standout_exact_r10.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/certs/cert_val_mixed_standout_exact_r10.json.gz), `[exact]`)
We exact-certify **`142`** standout Task 2 orbits over `ℤ[ω, φ]` (`128` exact Farkas `empty_W` certificates where `-(∑ hw9_k)` is strictly PD over `ℤ[ω]`, plus `14` exact `(T+1)`-cliques at `I_3/3`):
- `Val_165_KS13`, `m = 5`: 58 `empty_W` orbits (1,278 subsets) are excluded for all states. The remaining orbit (9 subsets) has an exact 9-clique at `I₃/3`.
- `Val_70`, `m = 5`: all seven orbits classified live by the numerical screen have an exact 9-clique at `I₃/3`.
- `Val_165_KS13`, `m = 6`: 70 `empty_W` orbits (1,665 subsets) are excluded for all states. Three further orbits (42 subsets) have exact 8-cliques at `I₃/3`. The remaining orbit (9 subsets) has numerical screening evidence.
- `Val_165_KS13`, `m = 7`: four Hesse-containing orbits (84 subsets) have exact 7-cliques at `I₃/3`.

---

## 3. Task 3 — Exhaustive Projective Search in `Val_70` / `Val_92`

### 3.1 Exact `Val_70` Projective Exclusion Theorem for `min(m, n) ≤ 6` (`[exact]`)
Certified in [cert_val70_proj_excl_r10.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/certs/cert_val70_proj_excl_r10.json.gz) (`144.1 KB`) over `ℤ[ω, φ]`:
- **Orthogonality structure on `Val_165` (`70` ONBs):** `570` orthogonal ray pairs under `Conv1` (`a^† b = 0`) and `245` under `Conv2` (`a^T b = 0`).
- **Theorem 3A (`Conv2: a^T b = 0`, `[exact]`):** There exist **ZERO projective `m × n` games (`1 ≤ m, n ≤ 70`)** in `Val_70` under `Conv2`. Proof: a single explicit `70`-trit word `w_conv2` is uncovered by all `70` Bob ONBs simultaneously; its restriction to any `A ⊆ Val_70` is uncovered by all `B ⊆ Val_70`.
- **Theorem 3B (`Conv1: a^† b = 0`, `[exact]`):** There exist **ZERO projective `m × n` games with `min(m, n) ≤ 6`** in `Val_70` under `Conv1` — in particular **ZERO `5×8`, `8×5`, `6×7`, `7×6`, `5×9`, `6×8`, `5×70`, or `6×70` projective games** (and by corollary `0 / 1,287` `5×8` and `0 / 1,716` `6×7` splits of `Val_165_KS13`).
  - *Proof structure:* Generate all `720` `S_6` automorphisms of `Val_70` from exact `ℤ[ω, φ]` generators preserving `orth1`; verify all `1,574` `4`-subset representatives `orb4` are pairwise `S_6`-inequivalent with Orbit-Stabilizer sum `916,895 == C(70, 4)`; on each `P ∈ orb4`, verify the exact **Two-Extension Non-Covering Lemma** partitioning `Val_70 \ P = U ⊔ M` (`26,376` `M`-extensions certified by a single `5`-trit word blocking all `65` `6`-extensions with `0` exceptions; all `20,416` killed orthogonal pairs inside `U` certified by explicit uncovered `6`-trit words). By monotonicity and symmetry of `a^† b = 0`, no `m × n` projective game with `min(m, n) ≤ 6` exists.
- **Exact Live Positive Controls inside the same certificate (`[exact]`):**
  - `9 × 70` projective game (`9` `Val_45` ONBs of `Val_165_KS13` vs `70` Bob ONBs in `Val_70`, `0 / 19,683` uncovered words under `Conv1`),
  - `4 × 12` Hesse–Titov non-projective POVM game (`Hesse copy 0` vs `12` `4`-outcome Titov POVMs living entirely on `Val_165`, with exact `ℤ[ω, φ]` completeness `|h⟩⟨h| + (2/3)∑_{s⊥h}|s⟩⟨s| = I_3` and `0 / 81` uncovered words).

### 3.2 Exhaustive C Extension to `m = 7` and `Val_92` ([val70_proj_search_r10.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/results/val70_proj_search_r10.json), `[numerical]`)
- `m = 5, 6` Alice in `Val_70` vs ALL `92` Bob POVMs (`Val_92` = `70 ONBs + 12 6-ETFs + 10 9-SICs`): **`0` hits** under both `Conv1` (`max_cov = 703/729` at `m = 6`) and `Conv2` (`max_cov = 681/729` at `m = 6`).
- `m = 7` Alice in `Val_70` (**all `C(70, 7) = 1,198,774,720` `7`-subsets** reduced mod `S_6` via all `131` `orb3`, `100,408,880` extensions checked) vs `Val_70` AND `Val_92` (`Conv1`): **`0` hits** (`max_cov = 2,179 / 2,187` at `[0, 2, 4, 7, 8, 14, 29]`, leaving `8` uncovered words).

---

## 4. Verification & Reproducibility

Two completely independent, zero-shared-import, zero-float-AST standard-library verifiers run cleanly on stock `/usr/bin/python3 -B`:
1. [verify_val_tails_r10.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/verify_val_tails_r10.py): exact `ℤ[ω, φ]` forward Sylvester minors + `ℚ(φ)` rank + full `S_6` (`720`) / `Stab(KS13)` (`36`) orbit distinctness & orbit-size verification + full tree/positive-control verification + cross-check against frozen Round 9 structure cert & screening JSONL + **`52 / 52` built-in non-vacuous hostile negative controls**.
2. [independent_verify_val_tails_r10.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/val_tails/independent_verify_val_tails_r10.py): independent scaled `ℚ(√5, √-3)` ring + independent `S_6` (`720`) & `Stab(KS13)` (`36`) orbit verification + reverse-order `Fraction` `LDL^†` PD test + reverse-order `2×2` Schur complement + reverse column-order `ℚ(√5)` elimination.

Run full suite + SHA-256 verification via:
```bash
bash round10/val_tails/verify_all.sh
```
