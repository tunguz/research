# PC-1816 Round 10 — Independent Skeptic Audit Report (`round10/verify/AUDIT.md`)

**Historical prefix receipts.** The original replay hashes below identify the round as recorded. After the round 12 amendments, the `RESULTS.md` prefixes are `[:60774]` = `35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc`, `[:69770]` = `b54b2a357a82cd4d96f2151fcd962f785d873c2dbc2b5ebe7660c50f8f20b92e`. [Amendment record](../../round12/amendments.json)

**Auditor:** `verifier` (independent zero-shared-import skeptic)  
**Environment:** Stock macOS `/usr/bin/python3 -B` (Python 3.9.6, stdlib only, assertions enabled, no `-O`, sandboxed, concurrency `<= 2` cores)  
**Verdict:** **ALL `6 / 6` ROUND 10 TRACKS PASS** (after `5` genuine defects across `3` tracks were caught and cleanly resolved with `0` certificate rebuilds).  
**Frozen R1–R9 baseline at the round-ten replay:** **`699 / 699` SHA-256** across all `31` prior manifests (`followup/`, `round2/`–`round9/`) verified intact; `RESULTS.md` (`69,770 B`, SHA-256 `20a172e28325f7ebeb3f5fdafd768a5b3f8ef11ee630468d40edf2f2bdd176ae`, prefix `[:60774]` `857a056b...`), `HANDOFF.md` (`27,349 B`, `bb04a38d...`), `nonmax/results/cegar_B8_state.json` (`ba5c1bd4...`), and `nonmax/results/cegar_P4B11_state.json` (`4cef8b12...`) untouched.  
**Global PC-1816 Status:** **`0` games `< 45`**, **`0` all-real games `< 49`** found; global minimum remains **OPEN** (`Cabello 5×9 = 45` `[literature]`; best all-real in repo: `Peres-33 7×7 = 49` `[exact]`).

---

**Round 12 correction.** The 33 Valentiner tail trees exclude four Bob settings at $I_3/3$. A singleton on the contained Hesse quadruple supplies no bound on the extra marginals available after adding settings. Cert 1 in the non-maximal-state track uses Hesse+B1. [Corrected results and registry audit](../../round12/README.md)

## 1. Consolidated Track Audit Matrix (`6 / 6` PASS)

| # | Track (Owner) | Board Seqs | Author `verify_all.sh` | Independent Audit Script | Track SHA | Built-in + CLI Tampers | Defects Resolved | Verdict |
|---:|---|---|---:|---|---:|---:|---:|:---:|
| 1 | `round10/proj13_complete/` (`proj13`) | `#142 → #145` | `34 s` (exit 0) | `audit_proj13_complete.py` (`182.50 s`) | `113/113` | `43 + 14 = 57/57` | `0` (1 minor note) | **PASS** |
| 2 | `round10/val_tails/` (`rigidity4`) | `#141 → #143 → #144 → #146` | `37 s` (exit 0) | `audit_val_tails.py` (`264.45 s`) | `12/12` | `52 + 18 = 70/70` | **`3/3` resolved** | **PASS** |
| 3 | `round10/sibling_families/` (`sum14_pair`) | `#147 → #148 → #149 → #150` | `0.68 s` (exit 0) | `audit_sibling_families.py` (`10.60 s`) | `15/15` | `41 + 16 = 57/57` | **`1/1` (+2 doc) resolved** | **PASS** |
| 4 | `round10/pattern_free/` (`pattern_free`) | `#151 → #153` | `11.80 s` (exit 0) | `audit_pattern_free.py` (`56.87 s`) | `11/11` | `36 + 16 = 52/52` | `0` (1 minor note) | **PASS** |
| 5 | `round10/nonmax_dev56/` (`lib8to11`) | `#152 → #154` | `0.50 s` (exit 0) | `audit_nonmax_dev56.py` (`9.48 s`) | `19/19` | `38 + 16 = 54/54` | `0` (2 minor notes) | **PASS** |
| 6 | `round10/family_4param/` (`rigidity_c2`) | `#165 → #166 → #167` | `50.64 s` (exit 0) | `audit_family_4param.py` (`78.82 s`) | `8/8` | `30 + 14 = 44/44` | **`1/1` resolved** | **PASS** |
| **Total** | **6 Round 10 tracks** | — | **`134.6 s`** | **6 zero-shared-import audits (`602.7 s`)** | **`178/178`** | **`240 + 94 = 334/334`** | **`5/5` resolved** | **6/6 PASS** |

Tree hygiene verified across all `6` author tracks and `round10/verify/`: `0` `__pycache__`, `.pyc`, `.pyo`, `.tmp`, `.so`, `.dylib`, or Mach-O/ELF binaries. All `7` author exact verifiers pass strict AST checks (stdlib-only imports, `0` float literals, `0` `float()` calls, `0` vacuous `and False`) and refuse `-O`, `PYTHONOPTIMIZE=1`, and unknown CLI flags.

---

## 2. Per-Track Independent Verification Details & Claim Labels

### Track 1: `round10/proj13_complete/` (`@proj13`) — **PASS**
- **Verified Exact Claims (`[exact]`):**
  - Independent canonical `K_{2,2}`-free census (`5×8`: `21,238`, `6×7`: `25,327`), exact `\mathbb{Z}[\omega]` Cabello `5×9 = 45` positive control (`R=33, E=78, 0/243` surv, `dropB0=8`) satisfying 100% of `9,952` `A_0`-star + `72,790` `E`-matrix clauses.
  - All `78/78` harvested Round 10 `M_lp` cores (`0` Cabello homomorphisms) + `12` referenced frozen cores (including reverse-Fraction `LDL^T` for SPD blocks = `90` total).
  - Independent CNF rebuild + lazy core slot-homomorphism verification + forward-trail pure-RUP LRAT replay of **ALL `26/26` compressed LRAT bundles** (`36,136,007 B`): `10/10` unconditional `5×8` `A_0`-star + `24/24` complete strata (`191` canonical `E`-matrices) totaling **`700,871` pure-RUP steps and `847` lazy core lemmas**.
  - Frontier sweep receipt (`86/988/0`) reconciled (`[numerical]`/`[negative search]`); `14/14` hostile CLI disk tampers rejected (`57/57` combined).
- **Minor Note (non-blocking):** `verify_all.sh` exercises `-O`/`PYTHONOPTIMIZE`/`--bogus` refusal via `--selftest` rather than top-level shell commands (independently confirmed via CLI in `audit_proj13_complete.py`).

### Track 2: `round10/val_tails/` (`@rigidity4`) — **PASS (3/3 defects resolved)**
- **Defects Caught (`#143`) & Verified Fixed (`#144`, `0` cert rebuilds):**
  1. Unchecked Task 1 `S_6` orbit distinctness / `orbit_size` / family constraints (`scr_rep != cert_rep` on `33/33` tails with `4` duplicate `(m, nr, nl)` buckets) and unchecked Task 2 `ks13_indices_in_val70` / `|Stab(KS13)|=36` / `ks13_orb_sz` in both verifiers -> fixed in both `verify_val_tails_r10.py` and `independent_verify_val_tails_r10.py`.
  2. Vacuous `and False` negative controls (`pd_neg_det`, `t2_wrong_hesse_flag`) and non-verifier Task 2 controls -> replaced with `52/52` genuinely non-vacuous controls routed through real verifier functions.
  3. Missing CLI/optimize guards (`6/6`) and tree-hygiene checks in `verify_all.sh` -> added and verified.
- **Verified Exact Claims (`[exact]`):**
  - Task 1: The Hesse quadruple alone has `W_C = {I_3/3}` (rank 8). At `G=I_3/3`, with `|S_6| = 720`, `33/33` pairwise distinct `S_6`-orbit R9 Valentiner tail trees exclude four settings using non-orthogonal mixed-perp bases (`246,775` tree nodes, `87,020` deduplicated `\mathbb{Z}[\omega]` separators).
  - Task 2: `128` `empty_W` Farkas duals verified via **3rd & 4th distinct PD methods** (`6×6` pure-integer Bareiss `S_3(2M)` + cyclic-`(1,2,0)` `\mathbb{Q}(\sqrt{-3})` `Fraction` `LDL^\dagger` with full reconstruction), and 14 cliques at $I_3/3$. Among KS13 orbits, the all-state empty counts are 58/59 for $m=5$ and 70/74 for $m=6$. Fixed-state cliques cover one more at $m=5$, three at $m=6$, all four at $m=7$, and the seven distinct `val70_m5_live` orbits. One six-basis KS13 orbit remains open. The stabilizer has order 36.
  - Task 3: `Val_70` `Conv1` (`570` edges) & `Conv2` (`245` edges, `70`-trit word, `orb4 = 1,574 / 916,895`, `M = 26,376`, `orth_killed = 20,416`) exact `m <= 6` projective exclusion + `9×70` & `4×12` positive controls.
  - All `5` receipts (including all `24,321` JSONL rows: `22,432 / 1,766 / 33 / 90`, `0` alarms `[numerical]`) reconciled; `18/18` hostile CLI disk tampers rejected (`12` primary + `6` independent, including regression tampers for duplicate `(10,30,310)` orbits and forged `ks13_orb_sz`; `70/70` combined).

### Track 3: `round10/sibling_families/` (`@sum14_pair`) — **PASS (1 math scope defect + 2 doc fixes resolved)**
- **Defects Caught (`#148`) & Verified Fixed (`#149`, `0` cert rebuilds):**
  1. **Theorem S2 `<=>` overstatement for general `n >= 1` (`REPORT.md:30,77`, `verify_sibling_families_r10.py:1573`):** `[2/7]` proves only necessity (`=>`) for all `n >= 1`; the converse (`U ~ F_3 => I_3/3 in W_C`) is **FALSE** at `n = 1` (`y = (1+\sqrt{3}, 1, 1)`, `H = 2 I_3 - |y><y|` PSD on `e_0^\perp, u_0^\perp`, `Tr(H) = -2\sqrt{3} < 0`) and `n = 2` (`y = (3-i\sqrt{3}, 3+i\sqrt{3}, 8)`, `H = 25 I_3 - |y><y|` strictly PD on all 3 planes, `Tr(H) = -13 < 0`). Fixed to `=>` for general `n >= 1`, noting exact `<=>` holds for `n in {3, 4, 6}` (and multiples of `3` or `4` by monotonicity) via `[3/7]` + Cert 2, `[numerical]` for `n = 5`, while `I_3/3 \notin W_C` at `n = 1, 2` even at `F_3`.
  2. Minor doc/comment mismatches (`REPORT.md:106` `m=7` counts `80/40`, `verify_sibling_families_r10.py:39,1348` `38 -> 41`, `:1410` `det=-5`) fixed cleanly.
- **Verified Exact & Numerical Claims:**
  - Theorem S1 (`[exact]`): `29` subgroups (`4+7+6+12`), all `-H = H`, `10` `S_3`-classes, `Stab(F_3) = H_3_1`, exact ray-by-ray `H_6_1(F_3) ~= F7`.
  - Theorem S2 (`[exact]`): independent 14-var `\mathbb{Z}`-polynomial matrix proof + 100 random `U(3)` stress tests + Haagerup uniqueness (`G_{22} >= max(G_{00}, G_{11})` and `I_3/3 in W_C => U ~ F_3` for all `n >= 1`).
  - `5/5` live exact positive controls (`Hesse 4×12`, `Cabello 5×9`, `Real 5×11`, `F7 7×7`, `H_6_1(F_3) 7×7`).
  - All `4` compressed `\mathbb{Q}(i, \sqrt{3})` certs (`298,394 B`) independently replayed via **reverse-`(2,1,0)` `LDL^\dagger` + recon**, **mixed-perp `(b_1, b_0 + i b_1)` reverse `(1,1)`-pivot Schur**, **reverse-column `\mathbb{Q}(\sqrt{3})` RREF**, and **direct unitary `D_g` orbit checks**: Cert 1 (`5` `W_C = \emptyset` Farkas duals), Cert 2 (`H_4_0(F_3)` `W_C = {I_3/3}`, rev-rk `8`, `243/243` words, `17`-clique -> `min >= 17`), Cert 3 (`H_4_2(F_3)` 1D segment `conv{I_3/3, diag(4,3,4)/11}`, rev-rk `7`, `243+243` words, all-state `11`-clique verified at `G_0, (G_0+G_1)/2, G_1` -> `min >= 11`), Cert 4 (`H_6_0(U_{Qi,2021})` nonmax-only `I_3/3` excluded `Tr=-183,767`, `diag(3,3,4)/10` in `W_C` `2,187/2,187` words, `10`-clique -> `min >= 10`).
  - All `4` `results/*.json` reconciled (`3,630` scan + `200` `F_3`-nbhd + `240` nonmax + `24` NM / `2,319` evals, `19` standouts, `0` alarms `[numerical]`/`[negative search]`); `16/16` hostile CLI disk tampers rejected (`57/57` combined).

### Track 4: `round10/pattern_free/` (`@pattern_free`) — **PASS**
- **Verified Exact & Negative-Search Claims:**
  - Exact zero-iff-game theorems Z1–Z4 (`[exact]`): `certs/exact_controls_r10.json` (`49,228 B`) independently replayed over `\mathbb{Q}(\sqrt{-3})` & ordered `\mathbb{Q}(\sqrt{2})` across `4` positive controls (`Cabello 5×9`, `F7 7×7`, `Peres-33 7×7`, `Titov 4×12` — all `||v||^2 > 0`, multiset-distinct settings & effects, `0` forward uncovered words, plus independent reversed Bob-word verification `0/19,683` on `Cabello 5×9`, `0/2,916` on `F7 7×7`, and `0/2,916` on `Peres-33 7×7`) + `10` negative controls (exact minimax identity & bi-Lipschitz sandwich) + `5/5` Theorem Z4 traps (including exact `L_harm(1,1,1) = 1/3, 1/4`) + independent numerical Z2 `(2,2,2)/(3,2,3)` & Z3 LSE uniform bound checks across 50 random tensors.
  - Deep 5-JSON reconciliation (`[numerical]`/`[negative search]`): Rediscovery Gate **FAILED (`0/3` benchmarks, `0/3,384` unaided starts across `43` configs, `0` hits even at `1e-3`) -> stop criterion properly triggered**; controlled `5×8`/`6×7` diagnostic scan (`21` configs, `1,612` starts, `0` hits); `5` basin profiles + `3` strict positive-curvature local minima (`0/200` descent, `0/200` negative curvature, `||g|| <= 3.75e-9`); `16/16` hostile CLI disk tampers rejected (`52/52` combined).
- **Minor Note (non-blocking):** `REPORT.md:64` proof of Theorem Z3 chains `0 <= max v - tau ln k <= smax_tau^{avg}(v)` instead of separating `0 <= smax_tau^{avg}(v)` and `max v - tau ln k <= smax_tau^{avg}(v)`; Theorem Z3 itself holds verbatim.

### Track 5: `round10/nonmax_dev56/` (`@lib8to11`) — **PASS**
- **Verified Exact & Numerical Claims:**
  - Theorem U1 (`[exact]`): `\lambda_{\max}(G) <= 2/3` and `\lambda_{\min}(G) > 0` for all `m >= 1` and all finite complex POVMs on `\mathbb{C}^3` independently verified mathematically and via exact characteristic-polynomial checks on every certified state.
  - Cert 1 (`33,556 B`, `\mathbb{Z}[\sqrt{-3}]`, singleton centre Hesse+B1 = E57 `[0,1,10,12,14]`) & Cert 2 (`2,423,987 B`, `5/5` rational Cayley records over `\mathbb{Q}/\mathbb{Q}(i)` + `W_R` witness) independently replayed via **cyclic-`(1,2,0)` `LDL^\dagger` + recon**, **`6×6` pure-integer Bareiss** (`\Delta_1..\Delta_6 > 0` for all `D=1` records), **direct Cayley equations `(I+A)U == (I-A)` & `U(I+A) == (I-A)`**, **pairwise distinctness of all `m` Alice settings & rays** across all `5` records (`rec_m5_SO3`, `rec_m5_U3`, `rec_m5_mix_33334`, `rec_m6_SO3`, `rec_m6_U3`), **explicit `3×3` Hermitian `M_x |r> == 0` matrix sums** across all `3,726` word/rayset decompositions, and **mixed-perp reverse Schur** dual checks.
  - Deep 7-file reconciliation (`[numerical]`): `P1 = 100` configs, `P2 = 48` trials / `21` viable / `19` witnesses, `P2D = 22` witnesses + `8` strictly non-decreasing `G(t)` paths (`48` points), `0` alarms; `16/16` hostile CLI disk tampers rejected (`54/54` combined).
- **Minor Notes (non-blocking):** (1) `verify_nonmax_dev56_r10.py` does not explicitly assert pairwise distinctness of Alice settings in `verify_single_record`, and `verify_all.sh` does not run a Mach-O/ELF binary check; both were independently verified clean by `audit_nonmax_dev56.py`. (2) `REPORT.md:44` proof of Theorem U1 Part 2 writes "conjugated by $J$" for the anti-unitary `\mathbb{C}^2` orthogonal-complement map $X \mapsto J X^T J^\dagger$ (since $I_V^T = I_V$, the conclusion $\sum p_{x,a,r} |\tilde q\rangle\langle\tilde q| = I_V$ holds verbatim).

### Track 6: `round10/family_4param/` (`@rigidity_c2`) — **PASS (1 harness defect resolved)**
- **Defect Caught (`#166`) & Verified Fixed (`#167`, `0` cert rebuilds):**
  - `17/30` built-in negative controls (`nc13..nc29`) previously wrapped single leaves in `mini_cert(leaf)` passed to `verify_box_cert(...)`, which rejected even unmutated valid leaves due to `verify_exact_partition` volume mismatch. Fixed by extracting `verify_single_leaf(...)`, asserting all `4` unmutated valid leaves (`P, EI, EA, CI`) PASS `verify_single_leaf`, routing `nc13..nc29` directly through `verify_single_leaf`, adding `must_contain` exact error-reason assertions on all `30/30` controls, and moving `verify_exact_partition` ahead of the leaf loop (cutting full replay from `85 s` to `50.64 s`).
- **Verified Exact & Numerical Claims:**
  - Theorem F0 (`[exact]`): exact rational half-angle fundamental domain `Q_+ U Q_-` (`|G_sym| = 72`, exact vol `25/216`, seamless `\delta = \pi/2` glue, `O(3)` slice at `t_4 = 0`), live exact `Cabello 5×9` (`\mathbb{Z}[\omega]`) and `Real 5×11` (`\mathbb{Q}`) positive controls, plus independent `1,000`-unitary surjectivity stress test (`500` random `U(3)`, `300` random `O(3)`, `200` zero-entry boundary `U(3)`) + newly discovered 4th island `U_{2/3}` (`|U|^2 = (J_3 + 3 I_3)/6`, `15`-clique, inside a `CI` leaf): `1,000/1,000` land inside non-pruned leaves, and `220/220` live float dual evaluations pass.
  - Full independent zero-float replay of **ALL `20,249` leaves** across all `3` box certs (`1,227,300 B`) in `49.33 s` via **axis-2 sweep-line disjointness** (exact vol `25/216` each), **mixed non-orthogonal perp `(b_1, b_0 + i b_1)` reverse Schur** perturbation kernel, and **reverse-`(2,1,0)` `LDL^T` + full reconstruction** on all `664` all-state `EA` Farkas bundles:
    - Theorem F1a (`[exact]`): `100.000%` of `O(3)` at `G = I_3/3` (`671` leaves: `130 P + 460 EI + 81 CI`).
    - Theorem F1b (`[exact]`): `100.000%` of `O(3)` hybrid ALL-STATE (`1,717` leaves: `261 P + 664 EA [92.2033% of non-pruned vol] + 708 EI + 84 CI`).
    - Theorem F2 (`[exact]`): `100.000%` of `4D` complex `U(3)` at `G = I_3/3` (`17,861` leaves: `3,534 P + 10,986 EI + 3,341 CI`).
  - Phase A + summary reconciled (`0` alarms `[numerical]`/`[negative search]`; transparent quantifier scope separating exact `I_3/3` / `92.203%` real all-state closures from numerical non-maximal island screening); `14/14` hostile CLI disk tampers rejected (`44/44` combined).

---

## 3. Audit Artifacts Owned by `round10/verify/`

- `round10/verify/audit_proj13_complete.py`
- `round10/verify/audit_val_tails.py`
- `round10/verify/audit_sibling_families.py`
- `round10/verify/audit_pattern_free.py`
- `round10/verify/audit_nonmax_dev56.py`
- `round10/verify/audit_family_4param.py`
- `round10/verify/AUDIT.md` (this report)
- `round10/verify/SHA256SUMS` (`7/7` manifest)

Unified end-to-end replay: `bash round10/verify_all.sh` (see [`round10/README.md`](../README.md) and [`RESULTS.md`](../../RESULTS.md) §12).
