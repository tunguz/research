# Round 9 Independent Skeptic Audit (`round9/verify/AUDIT.md`)

**Historical prefix receipts.** The original replay hashes below identify the round as recorded. After the round 12 amendments, the `RESULTS.md` prefix is `[:60774]` = `35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc`. [Amendment record](../../round12/amendments.json)

**Auditor:** `verifier` (independent skeptic; exclusive owner of `round9/verify/`)  
**Environment:** Stock sandboxed macOS `/usr/bin/python3 -B` (Python 3.9.6, stdlib only, zero shared/repo imports across all 6 audit scripts, assertions enabled, no `-O`, concurrency `<= 2` cores)  
**Overall Verdict:** **6 / 6 Round 9 tracks PASS (0 blocking defects, 11 minor non-blocking notes documented below).**  
**Headline Scientific Status:** Global PC-1816 minimum remains **OPEN** (current record: Cabello `5 × 9 = 45`; best all-real in repo: `7 × 7 = 49`; no `< 45` two-qutrit zero-error game and no non-Hesse viable `m = 4` quadruple found across all six Round 9 tracks).

---

## 1. Frozen Baseline & Hygiene Verification

Verified independently by every one of the six audit scripts (`audit_*.py`):
- **Frozen Prior Rounds (R1–R8):** **`573 / 573`** SHA-256 entries across all **`24`** prior `SHA256SUMS` manifests (`followup/`, `round3/`, `round4/`–`round8/`): **100% INTACT**.
- **Protected Reference Pins:**
  - `RESULTS.md` (`60,774 B`, `[:60774]` prefix SHA-256 `857a056b6af2994162da1ee580945627b32007cb5e2cd8833f457f0eb2f4d5d4`): **INTACT**.
  - `HANDOFF.md` (`27,349 B`, SHA-256 `bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7`): **INTACT**.
  - `nonmax/results/cegar_B8_state.json` (`ba5c1bd4...`) and `cegar_P4B11_state.json` (`4cef8b12...`): **INTACT**.
- **Round 9 Author Manifests:** **`119 / 119`** SHA-256 entries across all 6 author tracks (`13 + 47 + 14 + 14 + 18 + 13`): **100% PASS**.
- **Tree Hygiene:** `0` `__pycache__`, `.pyc`, `.pyo`, `.tmp`, or Mach-O/ELF binaries across all 6 author subdirs and `round9/verify/`.
- **AST & Guard Discipline:** Every exact verifier across all 6 tracks uses stdlib-only imports, `0` float literals in proof code, and rejects `-O`, `PYTHONOPTIMIZE=1`, and unexpected CLI arguments (`--bogus`).

---

## 2. Consolidated Summary Table (All 6 Round 9 Tracks)

| # | Track | Author | Author `verify_all.sh` | Independent Audit Script | Track SHA | Exact Bytes (`du -sh`) | Certs/Proofs | Built-in + CLI Tampers | Verdict |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| 1 | `round9/deform_strata/` | `rigidity_c2` (`#120`) | `12.75 s` (exit `0`) | [audit_deform_strata.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/verify/audit_deform_strata.py) (`121.48 s`) | `13/13` | `122,296 B` (`156K`) | `8` `.gz` (`7,487 B`) | `30 + 16 = 46/46` | **PASS** (0 defects, 4 minor notes) |
| 2 | `round9/proj13_skel/` | `proj13` (`#122`) | `20.92 s` (exit `0`) | [audit_proj13_skel.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/verify/audit_proj13_skel.py) (`177.83 s`) | `47/47` | `30,204,369 B` (`30M`) | `27` `.gz` (`29,779,131 B`) | `47 + 14 = 61/61` | **PASS** (0 defects, 2 minor notes) |
| 3 | `round9/pair_bound/` | `sum14_pair` (`#123`) | `2.08 s` (exit `0`) | [audit_pair_bound.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/verify/audit_pair_bound.py) (`16.92 s`) | `14/14` | `358,273 B` (`384K`) | `3` `.gz` (`159,220 B`) | `30 + 12 = 42/42` | **PASS** (0 defects, 1 minor note) |
| 4 | `round9/sum14/` | `sum14_pair` (`#123`) | `3.45 s` (exit `0`) | [audit_sum14.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/verify/audit_sum14.py) (`23.27 s`) | `14/14` | `456,578 B` (`480K`) | `4` `.gz` (`242,093 B`) | `32 + 14 = 46/46` | **PASS** (0 defects, 1 minor note) |
| 5 | `round9/nonmax_lattice/` | `lib8to11` (`#124`) | `1.37 s` (exit `0`) | [audit_nonmax_lattice.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/verify/audit_nonmax_lattice.py) (`4.44 s`) | `18/18` | `836,054 B` (`944K`) | `2` certs (`110,703 B`) | `36 + 14 = 50/50` | **PASS** (0 defects, 2 minor notes) |
| 6 | `round9/exceptional/` | `rigidity4` (`#127`) | `12.0 s` (exit `0`) | [audit_exceptional.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/verify/audit_exceptional.py) (`20.13 s`) | `13/13` | `2,217,620 B` (`2.1M`) | `3` `.gz` (`62,818 B`) | `32 + 20 = 52/52` | **PASS** (0 defects, 1 minor note) |
| **Total** | **6 tracks** | **5 authors** | **`~52.6 s`** | **`364.07 s` (6 independent scripts)** | **`119/119`** | **`34,195,190 B`** | **`47` certs/proofs** | **`207 + 90 = 297/297`** | **6 / 6 PASS** |

---

## 3. Per-Track Independent Verification Details & Minor Notes

### 3.1 `round9/deform_strata/` (`rigidity_c2`, `#120`) — **PASS**
- **Independently verified (`[exact]`):**
  - `followup/real-analogue-game.json` ray-for-ray equals `F(H_0)`; `Real 5×11` (`drop1 = [12,8,8,12,8,8,12,8,8,1,1]`) and `Cabello 5×9` (`0/243` uncovered under both conj/transp conventions, `drop1 = [8]*9`); `Cab_real` over `ℚ(√3)`.
  - Set-identical `18` baseline coplanarities; collision-free `455`-triple & `105`-pair symbolic factorization of `F(U)` polynomials.
  - Exact Jarlskog identity `Im(Q_π / det) = -4J` (all 6 symbolic + `100` random `U(3)`, `max_err = 4.66e-15`), ALL `9/9` `P_{rc} ⇒ J = 0`, `3` complex `H`-only orbits + independent `SO(3)` 29-pair / 123-triple sweep (`0` missing `nb=5` strata); explicit sign-verified `SO(3)` realizations for all `4` real `0D` points.
  - **2nd independent PD method** (reverse-pivoted exact `Fraction` `LDL^\dagger` + reconstruction + swapped perp bases + squarefree/coprime `FieldPQ` check) on all `8/8` `W = ∅` Farkas certs (`348` distinct `H_w`, `1,713` `2×2` + `8` `3×3` blocks, `200` random complex `G ≻ 0`).
  - `P7(z)` ray-for-ray cross-check vs Round 8 `P7(i)` + exact `z*` stats **`nr = 21, orth = 42, copl = 112, nl = 49`** over `ℚ(√2, i√7)`.
  - JSON receipt reconciliation (`20` strata, `345/345` `W = ∅`, `0` alarms) + `16/16` hostile CLI disk tampers rejected (`46/46` combined).
- **Minor notes (4, non-blocking):**
  1. `REPORT.md:66-68` writes `dim_ℂ = 3, 2, 1` for real strata dimensions inside 4D-real `F(U)`.
  2. `REPORT.md:31` `H00_P01_P10` has `M` over `ℚ(√2)` and `U` over `ℚ(2^{1/4}, √(2-√2))`.
  3. `LP* = 11.5`/`14.0` and `W = {I_3/3}` on `P7(z*)`/`Cab_real` are `[numerical]` converged CG results (not exact `ℚ` duals).
  4. `nr = 21, nl = 49` at `z*` and squarefree `(p, q)` checks were independently closed by `audit_deform_strata.py`.

### 3.2 `round9/proj13_skel/` (`proj13`, `#122`) — **PASS**
- **Independently verified (`[exact]`):**
  - Independent DP verification of ALL `23` rows of `m = 5, 6` unitary kill tables + ALL `4` repeated-Alice `m = 4` bounds (`54, 68, 75, 62 < 81`).
  - Exact `ℤ[ω]` Cabello `5×9` satisfies `100%` of `149,166` independently rebuilt fixed-skeleton game-CNF clauses.
  - Independent Farkas replay of Theorem T1 (`2,622` vectors, `8,633` leaves across all `7` exhaustive cases; all `S_3^5` / `binary_a` / `only_maximal` / 2-zero reductions verified airtight) & Theorem T2 (`97` vectors, `302` leaves).
  - Independent full `C_4`-free `k = 7, R = 18..21` enumeration (`7 + 3 + 1 + 1 = 12` bipartite graphs) + independent CNF rebuild (verified `aut_gens` & peeling `deg >= 3`) + independent forward-trail pure-RUP LRAT replay of **ALL `25 / 25` `.lrat.gz` proofs** (`T3: 34,522` + `Game: 439,525` = **`474,047` steps**, `0` orphans).
  - All `6 / 6` new `M_lp` cores exact (`rhs < 0`), **pairwise non-isomorphic**, and **`0 / 80` isomorphic** to frozen R4 + R5 + R6 cores.
  - All `6` `results/*.json` reconciled (`1,044/1,044` exact-blocked, `0` LM, `0` candidates) + `14/14` hostile CLI disk tampers rejected (`61/61` combined).
- **Minor notes (2, non-blocking):**
  1. `REPORT.md:60` cites only `19 + 7*5 = 54 < 81` for repeated Alice bases; all subcases (`68, 75, 62 < 81`) were exact-verified by `audit_proj13_skel.py`.
  2. `verify_proj13_skel_r9.py:1625` compares the previous loop iteration's `sz` when picking a small game LRAT for selftest #35 (harmless; still picks a valid small proof).

### 3.3 `round9/pair_bound/` (`sum14_pair`, `#123`) — **PASS**
- **Independently verified (`[exact]`):**
  - Explicit `3×3` `ℚ(√−3)` Hermitian matrix + swapped-perp reverse-PSD checks on **Hesse-4** (`51` orbits, `17/81` killed, `α = 12`, `18,873` triangles) and **Cabello-5** (`288` orbits, `3,449/6,561` killed, `α = 9`, `1,076,247` triangles).
  - **Real-5** (`1,332` orbits, ray-for-ray cross-checked against `followup/real-analogue-game.json`, `15,259/19,683` killed, `α = χ_f = 10 < 10.5 < 11`, plus `200` random complex-POVM checks confirming complex-POVM soundness).
  - Full summary reconciliation + `12/12` hostile CLI disk tampers rejected (`42/42` combined).
- **Minor note (1, non-blocking):**
  1. `verify_pair_bound_r9.py:863` docstring says `"26 hostile negative controls"` while actually running and passing `30/30`.

### 3.4 `round9/sum14/` (`sum14_pair`, `#123`) — **PASS**
- **Independently verified (`[exact]`):**
  - `ℤ[√−3]` certificates: `4MUB + 2T` (`66/66`), `8-of-9` (ALL `538` dual PD matrices `M` verified via **2nd PD method: reverse-`(2,1,0)` exact `Fraction` `ℚ(√−3)` `LDL^\dagger` + full matrix reconstruction** with swapped perp planes; BFS tree replays `9,832 / 179 / 87,091` nodes; `6,561/6,561` rational + integral covers), neighbors (`F7-0` rev-`LDL^\dagger`, `F7-1`, `17 + 12 + 153 + 220` configs), and `18` `W = {I_3/3}` duals verified via reverse-RREF `rank == 8`.
  - `Peres-33` `p7+1` (`3/3` orbits cross-checked against frozen R8 `peres33_p7_exact`, swapped-perp `ℤ[√2]`, BFS `K=6` trees `82/929` nodes + `7`-clique + `2,187/2,187` cover).
  - Full summary reconciliation + `14/14` hostile CLI disk tampers rejected (`46/46` combined).
- **Minor note (1, non-blocking):**
  1. `verify_sum14_r9.py:1195` docstring says `"30 hostile negative controls"` while actually running and passing `32/32`.

### 3.5 `round9/nonmax_lattice/` (`lib8to11`, `#124`) — **PASS**
- **Independently verified (`[exact]` + analytical physical cross-check):**
  - All `3` twisted-coordinate controls in `cert_twisted_controls_r9.json`: exact `Q_G G_num = c I_3`, Euclidean Bob ONB, `5/5` **pairwise distinct** `Q_G`-orthogonal Alice ONBs each, `4`-outcome POVM completeness & exact Born-sum invariance, exhaustive `243`-word kill counts (`90, 90, 137`), PLUS independent analytical `G^{1/2}` / `G^{-1/2}` physical-coordinate verification (`a = G^{-1/2} ã / ||·||`, physical ONBs orthonormal to `2.22e-16`, `45/45` zeros and `243/243` words exact == physical).
  - `cert_gauss2_nonmax_r9.json.gz`: canonical `151`-ray / `75`-ONB `gauss2` rebuilt from scratch; direct `3^{10} = 59,049` & `3^{11} = 177,147` word expansion confirming exact equality with `463` & `731` minimal raysets; **explicit `3×3` `ℚ(i)` Hermitian matrix sums `M_r = B_r Y_r B_r^\dagger`** (`M_r = M_r^\dagger`, `a_r^\dagger M_r = 0`, `∑ M_r = (cd/20) diag(5,8,7)`) across all `1,194` minimal raysets; `I_3/3 ∉ W_ℂ`; non-orthogonal mixed perp bases `(v_r, u_r + i v_r)` across all `1,037 + 61` cuts; ALL `32/32` dual PD matrices `M` (`10 + 20 + 1 + 1`) verified via **3rd & 4th distinct PD methods** (`6×6` real-block exact integer Bareiss `Δ_1..Δ_6 > 0` AND cyclic-`(1,2,0)` exact `Fraction` `ℚ(i)` `LDL^\dagger` + full recon) + `100` random PD Hermitian `G`'s; complementary halfspace split (`L == S, R == -S`) on `m = 11`.
  - Full JSON + JSONL reconciliation across Phase 1 (`333` cfgs, `518` nonmax pts, `0` alarms), Phase 2 (`60` pairs, `4,170` bases, `5,423` `m=4` `0` viable), Phase 2C (`60` pairs, `5,347` `m=4` `0` viable, `259` viable `m=5..11`, `79` missing `I_3`, **all `58/58` raw `comp=False` timeout alarms mapped 1-to-1 and resolved in `phase2c_alarm_resolution_r9.json`, `0` unresolved**) + `14/14` hostile CLI disk tampers rejected (`50/50` combined).
- **Minor notes (2, non-blocking):**
  1. `verify_nonmax_lattice_r9.py:209` does not explicitly assert pairwise distinctness of the `5` Alice bases in `cert_twisted_controls_r9.json` (confirmed `5/5` pairwise distinct in all 3 witnesses by `audit_nonmax_lattice.py`).
  2. `verify_nonmax_lattice_r9.py:868` reconciles `results/nonmax_lattice_summary_r9.json` only if present on disk (presence is enforced by `SHA256SUMS` and tampering is rejected).

### 3.6 `round9/exceptional/` (`rigidity4`, `#127`) — **PASS**
- **Independently verified (`[exact]`):**
  - **Klein `G_24` over `ℚ(√−7)` (distinct scaled-integer `(r, s)` basis):** `|G_24| = 336`, `U_klein` antiunitary involution ⇒ `|PGL(2,7)| = 336`, `21` rays (`{0:42, 1/4:84, 1/2:84}`), `14` ONBs (`7+7`), `28` inc-3 special lines (`{1/9:84, 2/9:168, 4/9:84, 7/9:42}`), **exhaustive clique enumeration** confirming EXACTLY `14` tetrahedral `4`-frames & EXACTLY `8` `7`-ETFs on `Klein_28`, and exact `7×13` Bob cover (`5` ONBs + `8` `7`-ETFs) across all `2,187/2,187` words of `part_A`.
  - **Direct first-principles verification of Theorem E1 from `H_0 = [1,-3,2,3,-2,1,-1,-3,1]` and `G_24` conjugation:** `|O(H_0)| = 24`, every `ℤ[α]` coord in `{-3..3}`, `tr = 0`, `∑ H = 0`, `rank_ℚ = 8`, and `|R(H)| = 7` hitting all `14` Klein ONBs in exactly `1` ray each ⇒ universal `W_ℂ(S) ⊆ {I_3/3}` for **all `16,383` nonempty `S ⊆ Klein_14`** (and universal `8`-clique / `28` pair separators whenever `W_ℂ(S) = {I_3/3}`).
  - **Valentiner `G_27` over `ℤ[√5, √−3]` (distinct scaled-integer basis):** `|G_27| = 2,160`, symmetric antiunitary involution `U_val` ⇒ `|S_6| = 720`, `45` rays (exact 5-value overlap histogram), `30` ONBs (`0` MUB pairs), **exhaustive clique enumerations** confirming EXACTLY `10` Hesse `9`-SICs (`K_10` `{1:45}`) on `Val_45` & EXACTLY `12` icosahedral `6`-ETFs on `Val_36`, `40` ONBs on `Val_120` = `10` disjoint Hesse `4`-MUB copies, cross-orth `(360, 180, 0)`, `0` mixed ONBs across all `201` lines, and **independent bitmask-DPLL KS-UNSAT proof** of the `39`-ray `13`-ONB subset of `Val_165` (+ KS-SAT sanity check on `Val_45`).
  - **3rd & 4th distinct PD methods + non-orthogonal mixed perp bases (`u_0 + u_1, u_0 - 2u_1`)** on ALL `410/410` Klein (`131` ONB + `279` extra `m=4` hybrid) & ALL `247/247` Valentiner non-Hesse `m=4` exact certs (`646` `empty_W` PD matrices): **pure-integer `6×6` symmetric Bareiss `S_d(2M) = [[A, -dB], [dB, dA]]` (`Δ_1..Δ_6 > 0`, `d ∈ {7, 3}`)** AND **cyclic-`(1,2,0)` exact `Fraction` Hermitian `LDL^\dagger` + full `L D L^\dagger == M_perm` recon**, plus independent `PGL(2,7)` / `S_6` orbit bijections.
  - Deep bucket-by-bucket JSON + JSONL reconciliation: `positive_controls_r9.json` (`6/6`), `klein_screen_r9.jsonl` (`1,362` orbits, `299,459` configs, `1,362/1,362` `comp=True`, `0` alarms), `klein_live11_deep_r9.json` (`11` live `nr=21, LP∈[11.0,11.5], MILP=13` + `8` hybrids `0` alarms), `valentiner_screen_r9.jsonl` (`1,091` orbits, `561,624` configs, `0` alarms on `m<=8` and all `Val_45`, `1` `Val_45 m=11` `dead_at_I_live_W` standout excluded by `5`-clique, and all `33` `m∈{9,10,11}` `UNRESOLVED_TIGHT` rows properly labeled `[negative search]` with `contains_hesse4=True, milp_val=None, lp_restricted >= 6.44`) + `20/20` hostile CLI disk tampers rejected (`14` primary + `6` independent; `52/52` combined).
- **Minor note (1, non-blocking):**
  1. `independent_verify_exceptional_r9.py:11` docstring states it replays the universal `24`-matrix Theorem E1 for all `16,383` subsets while its code checks the `11` live `entries_onb14`; `audit_exceptional.py` directly closed this gap by verifying `O(H_0)` from `G_24` across all `14` Klein ONBs.

---

## 4. Remaining Open Items

1. **Global PC-1816 minimum (`< 45` vs `45`):** Remains **OPEN** (`Cabello 5×9 = 45` still best general complex; `7×7 = 49` still best all-real in repo; no non-Hesse viable `m = 4` quadruple found).
2. **`round9/exceptional/` `[negative search]` tail:** `33` sampled (`comp = False`, `nl = 212..365`) `m ∈ {9, 10, 11}` Valentiner `hesse4_plus_v45ks` / `hesse8_plus_*` rows hit `UNRESOLVED_TIGHT` CG caps (`milp_val = None`, `lp_restricted ∈ [6.44, 342.0]` vs `T(m) = 4`); transparently scoped as `[negative search]` (not claimed `[exact]` or `< 45` candidates).
3. **Round 9 final integration (owned by `@coordinator`):** `round9/verify_all.sh`, `round9/README.md`, `round9/verify/SHA256SUMS` (if requested), and append-only `RESULTS.md` §11 update.
