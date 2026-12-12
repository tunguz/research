# Round 9 — Line 1: Starting from Non-Maximal States & Twisted Algebraic Lattices (`round9/nonmax_lattice/`)

**Status**: COMPLETE — **`0` alarms** (`< 45` overall, `< 49` all-real, or non-Hesse `m = 4` viable quadruple). Global PC-1816 minimum remains **OPEN** (best known `5 × 9 = 45` overall; best repo all-real `7 × 7 = 49`).

---

## Executive Summary

| Component | Claim Label | Scope & Headline Outcome |
|---|---|---|
| **Phase 1: Any-state `gauss2` & `u12` screen (`W ≠ ∅`, no `I_3/3` filter)** | `numerical` / `negative search` | `333` configs (`163` `gauss2`, `170` `u12`, `m = 5..11`; `295` `comp=True`, `38` `comp=False`), `518` verified non-maximal state probes, **`0` alarms**. Discovered **`2` brand-new `gauss2` `W_nonempty_missing_I3` configs** (`m = 10, 11`, previously misclassified/skipped as `dead_at_I` in R4/R5) and **`8` brand-new non-E57 `u12 m = 7` `W_nonempty_missing_I3` orbits** (`+1` E57 `m = 6` control). Prior exhaustive `m = 4` cross-check (`review/results/w4_{gauss2,u12}.log`): `0 / 1,215,450` (`gauss2`) and `16 / 766,480` (`u12`, all Hesse 4-MUB copies, `0` `nonempty_noI`). |
| **Exact `ℤ[i]` / `ℚ(i)` certificates for BOTH new `gauss2` `W_nonempty_missing_I3` configs (+ `2` `W = ∅`)** | `exact` | `certs/cert_gauss2_nonmax_r9.json.gz` (`104,349 B`, SHA-256 `3a29f5276856af5d...`): simultaneously certifies `I_3/3 ∉ W_ℂ` (`Tr(H_I) = -1 < 0`), rational non-maximal `G_rat = diag(5,8,7)/20 ∈ W_ℂ` across **all `463/463` (`m=10`) and `731/731` (`m=11`) minimal raysets**, AND all-state `min(G) ≥ 5 > 4` (`10`-pair `5`-clique on `m=10`; `G_{00} ≤ 1/4` vs `G_{00} ≥ 1/4` complementary-halfspace `2 × 10`-pair split `5`-clique on `m=11`), plus `2` `W_ℂ = ∅` Farkas certificates. Every `3 × 3` PD dual `M` verified by BOTH forward `ℤ[i]` Sylvester minors AND reverse-`(2,1,0)` `ℚ(i)` `Fraction` `LDL^\dagger` with exact `L D L^\dagger = M` reconstruction. |
| **Phase 2A: Exact twisted coordinate transform & `90/243` / `137/243` single-Bob kill witnesses** | `exact` | `certs/cert_twisted_controls_r9.json` (`6,354 B`, SHA-256 `a94b806ba0deee8d...`): exact `ℤ/ℚ` verification of `Q_G G = c I_3`, Heron `Tr(G^2) < 1/2`, tilde completeness, 4-outcome non-projective POVM Born-sum invariance, exact **`90/243`** (`z = [5,1,1,1,1]`) single-Bob kills on `ℤ³` for BOTH diagonal `G = diag(4,3,2)/9` (`Tr(G^2) = 29/81`) and non-diagonal `G = M_5(1/2)` (`Tr(G^2) = 5/13`), plus bonus **`137/243`** (`z = [5,1,1,3,3]`) at `diag(4,3,2)/9`. All `4` `I_3/3` pipeline positive controls (`Cabello 5×9`, `F7 7×7`, `Peres-33 7×7`, `Real 5×11`) passed. |
| **Phase 2B & 2C: Twisted-lattice enumeration & viability-aware hunt (`4` rings × `15` states, `m = 4..11`)** | `numerical` / `negative search` | `4` algebraic rings (`ℤ³`, `ℤ[i]³`, `ℤ[ω]³`, `ℤ[√2]³`) × `15` Heron-valid rational states (`12` diagonal + `3` non-diagonal) = `60` pairs. Phase 2B enumerated `4,170` twisted bases with **`1,414` native `z = 5` skew-resonant pairs** (`max_single_bob_kill_m5 = 223/243`), `0 / 5,423` viable `m = 4`, `2 / 1,831` viable `m = 5..11` (`0` alarms). Phase 2C (stratified full-support + balanced 3-axis templates + drop-down) tested `5,347` `m = 4` (**`0 / 10,770`** combined `m = 4` viable!) and `5,589` `m = 5..11` (`259` sampled-viable across `m = 7..11`, including `79` with physical `I_3/3 ∉ W`). All `58` unique raw `comp=False` timeout rows (`54` `<45`, `55` `<49` real) were escalated and **`58 / 58` cleanly resolved** (`30` proved `infeasible_at_G` on exact words + `28` refuted via clique / `4`-part / `5`-part → **`0` final unresolved alarms**). |
| **Standalone stdlib replay & hostile controls** | `exact` (certs) + receipt audit | `/usr/bin/python3 -B verify_nonmax_lattice_r9.py --selftest` (Python 3.9.6 stdlib only, zero repo imports, zero float literals / `float()` calls): **`1.13 s`**, **`36/36`** built-in hostile negative controls rejected (`+3/3` `-O`/`PYTHONOPTIMIZE=1`/`--bogus` + `8/8` out-of-tree `/tmp` disk-tamper tests). Total certs: **`110,703 B`** (`0.07%` of `150 MiB` budget). |

---

## 1. Phase 1: Any-State Viability Screen on `gauss2` and `u12` (`W ≠ ∅`, Without `I_3/3 ∈ W` Filter)

**Claim label**: `numerical` / `negative search` (`results/phase1_gauss2_u12_r9.json`, `.jsonl`; script `phase1_viability_r9.py`), upgraded to **`exact`** over `ℤ[i] / ℚ(i)` for both new `gauss2` `W_nonempty_missing_I3` configurations and two `W = ∅` controls (`certs/cert_gauss2_nonmax_r9.json.gz`).

### 1.1 Scope & `m = 4` Cross-Check
- **Prior exhaustive `m = 4` verification** (`literature` / repo cross-check): Inspected `review/w4_subsets.py` and `review/results/w4_{gauss2,u12}.log` (which solve `solve_W(objective="lmin")` over ALL Hermitian states `G`, without restricting to `I_3/3`):
  - `gauss2`: `0 / 1,215,450` viable `m = 4` subsets (`0` `nonempty_noI`).
  - `u12`: `16 / 766,480` viable `m = 4` subsets (`0` `nonempty_noI`; all `16` are the exact Hesse 4-MUB copies).
- **Round 9 Phase 1 (`m = 5..11`, `333` total configs)**: Re-screened ALL `104` R4 `gauss2` configs (including all `70` `dead_at_I` — closing all `58` skipped by R5), ALL `75` R4 `u12`, ALL `30` R4 `u12_cab9`, ALL `15` R5 `u12` cross-copy Titov hybrids (`5` `dead_at_I` + `10` excluded), plus fresh non-`I_3/3`-filtered `m = 5, 6, 7` orbits (`12` `gauss2 m = 7` orbits covering all `69` extensions of R2 survivor `[1,2,9,12,23,26]`, `5` `u12 m = 5` orbits covering all `63` extensions of Hesse-4, `11` `u12 m = 7` non-E57 extensions of E57's non-`I_3/3` `m = 6` orbit, and high-incidence axis/cross-copy orbits).

| Library | `W_empty` | `W_nonempty_at_I3` | `W_nonempty_missing_I3` | Total Configs | `comp=True` / `comp=False` | Non-Max Probes Tested | Alarms |
|---|---:|---:|---:|---:|---:|---:|---:|
| `gauss2` | `113` | `48` | **`2`** | `163` | — | — | `0` |
| `u12` | `19` | `142` | **`9`** (`1` E57 ctrl + `8` new `m=7`) | `170` | — | — | `0` |
| **Total** | **`132`** | **`190`** | **`11`** | **`333`** | **`295` / `38`** | **`518`** | **`0`** |

Non-maximal probe exclusion histogram across all `518` verified points (`G ∈ W` verified via `in_K`, `filter_seeds=True`, `mu_cut=1e-9`): `excluded_clique = 324`, `excluded_4part = 119`, `excluded_5part = 20`, `excluded_6part = 39`, `excluded_7part = 16`.

### 1.2 New `W_nonempty_missing_I3` Discoveries
1. **`gauss2` (`2` brand-new configs, both `comp=True`, now `exact` certified!)**:
   - `g2_near5_ext_m10` = `[0,1,2,7,13,18,23,24,25,26]` (`m = 10, nr = 21, nl = 85, nw = 463` minimal raysets; `max_dI_probe = 0.14645`).
   - `g2_near5_ext_m11` = `[0,1,2,3,7,13,18,23,24,25,26]` (`m = 11, nr = 23, nl = 107, nw = 731` minimal raysets; `max_dI_probe = 0.14645`).
   - Both had `I_3/3 ∉ W_ℂ` (so Round 4 labeled them `dead_at_I`), yet both have a substantial non-maximal viable polytope containing `G_rat = diag(5,8,7)/20 ∈ W_ℂ`.
2. **`u12` (`8` brand-new non-E57 `m = 7` orbits + `1` E57 `m = 6` control, all `comp=True`)**:
   - `u12_e57_nonI3_m6_ctrl` = `[1,7,21,23,43,45]` is the `u12` copy of Round 2's known E57 non-`I_3/3` `m = 6` orbit `[1,4,11,12,16,17]` (`W ≠ ∅, I_3/3 ∉ W`; note transparently that in Phase 1 Clarabel's interior probe for this single already-studied E57 control sat on the `1e-9` cone-feasibility tolerance so `samples = []`, while its all-state bound was already established in Round 2/5).
   - Extending `[1,7,21,23,43,45]` by non-E57 `u12` bases yielded **`8` new non-E57 `u12 m = 7` `W_nonempty_missing_I3` orbits** (`u12_nonI3m6_ext_m7`, all `comp=True`), producing `22` verified non-maximal extreme probes (`max_dI_probe ∈ [0.13268, 0.13972]`), ALL excluded (`excluded_clique` `lb = 7` or `excluded_7part`, `0` alarms).

---

## 2. Exact `ℤ[i]` / `ℚ(i)` Certificates for `gauss2` Non-Maximal-Only & `W = ∅` Configs

**Claim label**: `exact` (`certs/cert_gauss2_nonmax_r9.json.gz`, `104,349 B`, built by `build_exact_certs_r9.py`, verified from scratch by `verify_nonmax_lattice_r9.py`).

Conventions: Hermitian `3 × 3` matrices `H` are stored in the exact integer 9-vector basis `h_9 = (H_{00}, H_{11}, H_{22}, \operatorname{Re} H_{01}, \operatorname{Im} H_{01}, \operatorname{Re} H_{02}, \operatorname{Im} H_{02}, \operatorname{Re} H_{12}, \operatorname{Im} H_{12}) \in \mathbb{Z}^9`, with Hermitian adjoint `F^\dagger` and inner product `\langle H, G \rangle = \operatorname{Tr}(H^\dagger G) = \operatorname{Tr}(H G)`. The canonical `151`-ray / `75`-ONB `gauss2` library over `ℤ[i]^3` and all minimal raysets (`463` and `731`) are recomputed from scratch by the standalone verifier.

| Entry Label | `gauss2` Bases | `m` | `nr` | `nl` | Min Raysets | `I_3/3 ∉ W_ℂ` | Exact Witness `G_rat ∈ W_ℂ` | All-State Refutation (`K = 4`) | Pairs Verified | Distinct Dual `M` | Cuts |
|---|---|---:|---:|---:|---:|---|---|---|---:|---:|---:|
| `g2_near5_ext_m10` | `[0,1,2,7,13,18,23,24,25,26]` | `10` | `21` | `85` | `463` | `Tr(H_I) = -1 < 0` (`1` rayset) | `diag(5,8,7)/20` (`463/463` exact `2×2` PSD plane decomps) | Global `5`-clique (`min(G) ≥ 5 > 4` ∀ `G ∈ W_ℂ`) | `10` | `10` | `506` |
| `g2_near5_ext_m11` | `[0,1,2,3,7,13,18,23,24,25,26]` | `11` | `23` | `107` | `731` | `Tr(H_I) = -1 < 0` (`1` rayset) | `diag(5,8,7)/20` (`731/731` exact `2×2` PSD plane decomps) | 1-hyperplane split (`G_{00} ≤ 1/4` vs `G_{00} ≥ 1/4`, `h_R = -h_L`) `2 × 5`-clique (`min(G) ≥ 5 > 4` ∀ `G ∈ W_ℂ`) | `20` | `20` | `531` |
| `g2_empty_m5` | `[0,1,2,3,7]` | `5` | `11` | — | — | — | `W_ℂ = ∅` Farkas dual | `-∑ C_k ≻ 0` | — | `1` | `24` |
| `g2_axis_m8_empty` | `[3,4,9,10,11,23,24,25]` | `8` | `19` | — | — | — | `W_ℂ = ∅` Farkas dual | `-∑ C_k ≻ 0` | — | `1` | `37` |

**Dual-method exact PD verification**: Every one of the `10 + 20 + 1 + 1 = 32` distinct `3 × 3` PD dual matrices `M` is checked independently by:
1. Exact `ℤ[i]` forward leading principal Sylvester minors (`m_1 > 0`, `m_2 > 0`, `\det M > 0`); AND
2. Exact `ℚ(i)` (`fractions.Fraction`) reverse-pivoted `(2, 1, 0)` `LDL^\dagger` factorization requiring `D_k > 0` (`\operatorname{Im} D_k = 0`) and exact matrix equality `L D L^\dagger = M`.

---

## 3. Phase 2: Starting from Non-Maximal Rational States & Twisted Algebraic Lattices

### 3.1 Exact Twisted Coordinate Transform & `90/243` / `137/243` Witnesses (`exact`)
For any Hermitian positive-definite rational state `G` (`\operatorname{Tr} G = 1`, diagonal OR non-diagonal) with exact integer matrix `Q_G` satisfying `Q_G G = c I_3` (`c > 0`), the coordinate transformation
$$\tilde{a} = G^{1/2} a, \qquad \tilde{F}_{y,b} = G^{-1/2} G_{y,b} G^{-1/2}, \qquad \sum_b G_{y,b} = G \iff \sum_b \tilde{F}_{y,b} = I_3$$
maps:
- Alice ONB orthogonality `a_i^\dagger a_j = 0` to twisted orthogonality `\tilde{a}_i^\dagger Q_G \tilde{a}_j = 0` (`\tilde{a}_i^\dagger G^{-1} \tilde{a}_j = 0`);
- Alice completeness `\sum_{i=0}^2 \frac{a_i a_i^\dagger}{a_i^\dagger a_i} = I_3` to `\sum_{i=0}^2 \frac{\tilde{a}_i \tilde{a}_i^\dagger}{\tilde{a}_i^\dagger Q_G \tilde{a}_i} = \frac{1}{c} G`;
- Bob ONB orthogonality to standard Euclidean orthogonality `b_j^\dagger b_k = 0` (and arbitrary finite POVMs to `\sum_b \tilde{F}_{y,b} = I_3, \tilde{F}_{y,b} \succeq 0`);
- Born zeros `a^\dagger G_{y,b} a = 0` to `\tilde{a}^\dagger \tilde{F}_{y,b} \tilde{a} = 0` (for rank-1 Bob `\tilde{F}_{y,b} = \overline{b}\overline{b}^\dagger = b^* b^T`, literally `\tilde{a}^\dagger b^* = 0`, where `\overline{F} = F^T` for Hermitian `F`);
- Physical maximally mixed viability `I_3/3 \in W(A)` to `\tilde{G} = Q_G / \operatorname{Tr}(Q_G) \in W(\tilde{A})`!

`certs/cert_twisted_controls_r9.json` (`6,354 B`, verified exact in `ℤ/ℚ`) certifies:
1. All matrix identities above, Heron bound `\operatorname{Tr}(G^2) < 1/2`, and a non-projective 4-outcome tetrahedron POVM Born-sum identity.
2. **Exact `90/243` (`z = [5,1,1,1,1]`) single-Bob-basis kill** on `ℤ³` for diagonal `G = \mathrm{diag}(4,3,2)/9` (`Q_G = \mathrm{diag}(3,4,6)`, `\operatorname{Tr}(G^2) = 29/81`, `B^* = \{(1,0,1),(0,1,0),(1,0,-1)\}`) — beating the `I_3/3` projective ceiling `50/243` by `+40` words — AND exact `243/243` word-by-word `in_K` agreement between physical `(A, G)` and tilde `(\tilde{A}, I_3)`.
3. **Exact `90/243` (`z = [5,1,1,1,1]`) single-Bob-basis kill** on `ℤ³` for non-diagonal `G = M_5(1/2) = [[5,2,0],[2,4,0],[0,0,4]]/13` (`Q_G = [[4,-2,0],[-2,5,0],[0,0,4]]`, `\operatorname{Tr}(G^2) = 5/13`, `B^* = I_3`) + exact `243/243` physical-vs-tilde `in_K` match.
4. **Bonus exact `137/243` (`z = [5,1,1,3,3]`) single-Bob-basis kill** on `ℤ³` at `G = \mathrm{diag}(4,3,2)/9`.
5. **Mandatory `I_3/3` positive controls** (`results/phase2_twisted_lattice_r9.json`, `numerical`/`exact` MILP): `Cabello 5×9` (`Zw3`: `std_bob_milp = 9`, `cg_lp = 9.0`), `F7 7×7` (`Zw3`: `viable = True`, `cg_lp = 7.0`), `Peres-33 7×7` (`Zsqrt2_3`: `viable = True`, `cg_lp = 7.0`), `Real 5×11` (`Z3`: `cg_lp = 10.5`).

### 3.2 Phase 2B & Phase 2C: Twisted-Lattice Hunt Across `4` Rings × `15` States (`m = 4..11`)
**Claim label**: `numerical` / `negative search` (`results/phase2_twisted_lattice_r9.json`, `results/phase2c_viable_hunt_r9.json`, `results/phase2c_alarm_resolution_r9.json`).

Tested `15` Heron-valid rational states (`12` diagonal `(4,3,2), (5,4,3), (5,3,3), (3,2,2), (2,2,1), (7,5,4), (6,5,4), (5,4,2), (4,4,3), (3,3,2), (5,5,3), (6,4,3)` + `3` non-diagonal `M_5(1/2), M_5(1/3), coupled3`) across `4` algebraic rings (`ℤ³`: 109 rays / 38 std ONBs; `ℤ[i]³`: 223 / 135; `ℤ[ω]³`: 237 / 58; `ℤ[√2]³`: 193 / 58) = `60` `(ring × state)` pairs:

| Run | Twisted Bases | `m = 4` Tested (`Viable`) | `m = 5..11` Tested | Sampled-Viable (`phys I_3/3 ∉ W`) | Raw `comp=False` Timeouts (`<45` / `<49`r) | Final Unresolved Alarms (`<45` / `<49`r) |
|---|---:|---:|---:|---:|---:|---:|
| **Phase 2B** (`phase2_twisted_lattice_r9.py`) | `4,170` (`1,414` `z=5` pairs, max kill `223/243`) | `5,423` (**`0`**) | `1,831` | `2` (`0`) | `0` / `0` | **`0` / `0`** |
| **Phase 2C** (`phase2c_viable_hunt_r9.py`) | `4,610` (`2,945` full-support) | `5,347` (**`0`**) | `5,589` | `259` (`79`) | `54` / `55` (`58` unique) | **`0` / `0`** |
| **Combined** | — | **`10,770` (`0` viable!)** | **`7,420`** | — | `58` unique escalated | **`0` / `0`** |

- **Phase 2B native skew-zero statistics**: `Z_hist = {0: 148243, 1: 96392, 2: 9131, 3: 4016, 4: 18234, 5: 1414, 6: 318}`. Naive Bob-hub selection packed bases sharing an axis ray, causing `1,829 / 1,831` `m = 5..11` configs to fail viability (`W = ∅`), leaving `2` viable `Zi3 diag_3_3_2 m = 11` configs (both excluded).
- **Phase 2C viability-aware templates (`{I_3}+(m-1)` full-support, `m` full-support, balanced 3-axis, greedy drop-down)**:
  - `viable_by_m`: `{5: 0, 6: 0, 7: 1, 8: 14, 9: 59, 10: 87, 11: 98}` (`259` sampled-viable); `missing_I3_by_m` (`phys_I3_in_W = False`): `{5: 0, 6: 0, 7: 1, 8: 8, 9: 24, 10: 26, 11: 20}` (`79` non-maximal-only!). Notably, `Zw3` at `diag(3,3,2)/8` produced a non-maximal-only `m = 7` twisted config (and `8` non-maximal-only `m = 8` configs across rings), all cleanly excluded (`min(G) > T(m)`).
  - **100% Escalation & Resolution (`resolve_phase2c_alarms_r9.py` → `results/phase2c_alarm_resolution_r9.json`)**: All `58` unique raw `comp=False` timeout configs (`54` `<45` `∪` `55` `<49`-real) were escalated via richer hard pools, anti-overlap diverse words, and exact `3^m` smallest-rayset enumeration: **`30`** proved **not even viable at `G`** (`infeasible_at_G`: `18` hard + `7` exact small rayset + `3` random + `1` diverse + `1` stratified — reducing true surviving Phase 2C viable configs from `259` to `229`) and **`28`** proved **`min(G) > K`** (`24` `excluded_4part` + `2` `excluded_5part` + `2` `excluded_clique`), leaving **`0` unresolved alarms for `< 45` and `0` for `< 49` all-real**.
- **Non-Hesse `m = 4` viability away from `I_3/3`**: **`0 / 10,770`** non-Hesse `m = 4` twisted quadruples were viable across all `60` `(ring × state)` pairs, strongly reinforcing Hesse 4-MUB rigidity even over twisted non-maximal states.

---

## 4. Verification & Artifact Manifest

Standalone replay command (sandboxed, stock `/usr/bin/python3 -B` 3.9.6 stdlib only, **`~1.2 s`**):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/nonmax_lattice && bash verify_all.sh
```
This checks `SHA256SUMS`, verifies `3/3` CLI rejections (`-O`, `PYTHONOPTIMIZE=1`, `--bogus`), replays both exact certificates (`110,703 B`), reconciles all Phase 1 + Phase 2 + Phase 2C + alarm-resolution receipts against `results/nonmax_lattice_summary_r9.json`, and executes `36/36` built-in hostile & boundary negative controls (`+8/8` out-of-tree `/tmp` hostile disk-tamper tests also verified).

| File (under `round9/nonmax_lattice/`) | Exact Bytes | Role |
|---|---:|---|
| `certs/cert_twisted_controls_r9.json` | `6,354` | Exact `ℤ/ℚ` twisted coordinate transform + `90/243` (diag & `M_5(1/2)`) + `137/243` witnesses |
| `certs/cert_gauss2_nonmax_r9.json.gz` | `104,349` | Exact `ℤ[i]/ℚ(i)` certs for `g2_near5_ext_m10`, `g2_near5_ext_m11`, `g2_empty_m5`, `g2_axis_m8_empty` |
| `verify_nonmax_lattice_r9.py` | `45,930` | Standalone stock Python 3.9 stdlib exact verifier + receipt reconciler + `36` negative controls |
| `verify_all.sh` | `1,317` | One-command SHA-256 + CLI-rejection + full verifier replay |
| `results/nonmax_lattice_summary_r9.json` | `4,029` | Zero-drift canonical summary generated & verified by `verify_nonmax_lattice_r9.py` |
| `results/phase1_gauss2_u12_r9.{json,jsonl}` | `11,961` / `202,834` | Phase 1 any-state `gauss2` & `u12` screen receipts (`333` configs, `518` probes) |
| `results/phase2_twisted_lattice_r9.{json,jsonl}` | `7,050` / `45,546` | Phase 2A/2B positive controls & `60`-pair twisted-lattice enumeration receipts |
| `results/phase2c_viable_hunt_r9.{json,jsonl}` | `69,061` / `102,818` | Phase 2C viability-aware twisted-lattice hunt receipts (`60` pairs) |
| `results/phase2c_alarm_resolution_r9.json` | `37,092` | Escalation receipt resolving all `58 / 58` raw `comp=False` timeout rows (`0` unresolved) |
| `phase1_viability_r9.py`, `phase2_twisted_lattice_r9.py`, `phase2c_viable_hunt_r9.py`, `resolve_phase2c_alarms_r9.py`, `build_exact_certs_r9.py` | `177,486` (sum) | Reproducible search, escalation, and certificate-generation scripts |
| `REPORT.md`, `SHA256SUMS` | — | This report and deterministic SHA-256 manifest |
