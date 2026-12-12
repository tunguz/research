# PC-1816 · Round 8 Independent Skeptic Audit (`round8/verify/AUDIT.md`)

**Historical prefix receipts.** The original replay hashes below identify the round as recorded. After the round 12 amendments, the `RESULTS.md` prefix is `[:48567]` = `d6987170924d7085ab4858b67cc065bbea7d5c30de60668a8b891a5ea508b84c`. [Amendment record](../../round12/amendments.json)

**Overall verdict:** **PASS** across all **four** Round 8 tracks (`synth_cont` / `proj13`, `m56_bounds` / `rigidity4`, `hunt_alg_povm` / `lib8to11`, `c2_sos` / `rigidity_c2`), after resolving `3` genuine defects caught on the first pass of `round8/m56_bounds/` (`#86` → `#88`, zero `.json.gz` certificate rebuilds). **The global PC-1816 minimum question product remains OPEN** (current overall record: Cabello's complex `5 × 9 = 45`, `literature`; **NEW repository all-real record: Peres-33 `7 × 7 = 49` over `ℚ(√2)`, `exact`**, beating `Real 5 × 11 = 55` by `6` and tying complex `F7 7 × 7 = 49`; zero `< 45` games found). All protected paths (`followup/`, `nonmax/results/cegar_*.json`, `round3/`–`round7/`, `RESULTS.md`, `HANDOFF.md`) are untouched and verified by SHA-256.

**Round 8 headline exact milestones (independently verified with zero floating-point proof steps):**
1. **`round8/hunt_alg_povm/` (`lib8to11`) — NEW All-Real `Peres-33 7×7 = 49` Zero-Error Game + `99.9958%` Peres-33 & `49/50` Flagship All-State Closures (`exact`):**
   - **New repository all-real record (`exact`):** `Peres-33 p7` (`7` real ONBs, `21` rays) vs `6` real ONBs + `1` four-outcome regular tetrahedron POVM (`22` total Bob outcomes) over `ℚ(√2)` at `|Φ₃⟩` (`certs/peres33_7x7_real_game_r8.json`, `10,359 B`). Cuts Cabello's projective Peres-33 `7×9 = 63` by `14`, beats `followup/real-analogue-game.json` (`5×11 = 55`) by `6`, and ties complex `F7 7×7 = 49`. All `49/49` `(x, y)` exact Born win probabilities `== 1`, `2,187/2,187` fwd & `2,916/2,916` rev words excluded (`0` uncov), every Bob setting indispensable (`drop1 = [36]*6 + [48]`), exact classical max **`48/49`** across all `6,377,292` deterministic strategies (`252` optimal Alice words).
   - **`Peres-33` `m = 5, 6, 7` (`exact`, `ℤ[√2]`):** **`1,277 / 1,278` `O(3, ℤ)` orbits = `23,815 / 23,816` (`99.9958%`)** proved all-state (`m=5`: `249/249`, `m=6`: `432/432`, `m=7`: `596/597`; unique uncertified orbit is `p7`, `sz = 1`, refuted for `K = 6` numerically at `I₃/3` + `12/12` extreme non-max). Priority #1 near-miss `sqrt2_real_ext m=6` (`4/729` uncovered projectively) proved `W = ∅` all-state (`46` cuts), alongside `13` other `ℤ[√2]` flagships (`1,287` total `ℤ[√2]` certs).
   - **`ℤ[√-3]` flagship bundle (`exact`, `0` `G`-splits):** **`12 / 13` `Stab(Titov-12)` orbits = `123` configs (`49 / 50` flagship specs)** proved all-state (`Cabello-5`, `7/7` `F7` drop-1, `17/17` `Cabello-5+1`, `12/12` `Cabello-5+1T`, `12/12` `4MUB+1T`; only `mubf6_75_m7` open).
   - **Negative search (`numerical` / `negative search`):** `8,002` raw JSONL tasks (`7,974` `comp=True`, `28` `comp=False` accounted for) + `27/27` exhaustive `comp=True` `Peres-33 p7+k` (`255` cfgs) + `604` non-max probes; `0` unresolved alarms (the `hunt_p345` tight hit maps to `F7` via exact `G432[216]`).
2. **`round8/c2_sos/` (`rigidity_c2`) — `> 3×` Jump on Universal `4×B` State Bounds (`λ₃ > 0.089368479`), Sharp All-`ℂ^d` SOS, & Exact Part B Hesse / Farkas Barriers (`exact`):**
   - **Zero unproved `Thm U2` corner reduction** (explicitly restricted to `c_sp ≥ c_sab ≥ 0, c_sr ≥ 0`; never invoked when `-sr2 < 0`). Complete all-stratum closure verified over `ℚ[vars]`, incl. self-contained `M₃ = 0` closure into `v > 0` `H_i(v)`, `u₃ = 0` subharmonic disk Laplacian, `u₂ = u₃ = 0`, and `rank(Ψ) ≤ 2` Naimark lift.
   - **Sharp (`ε = 0`) all-`ℂ^d` 81×81 `S₄ × PT₁₆` SOS:** **Thm A1** `2 sp2 + sr2 ≤ 4` (`422 B`, `Tr G² ≤ (√33 − 3)/6 < 0.457427109` in all `ℂ^d`, yielding qutrit `λ₃ > 0.045706519`, `> 1.54×` R7) + **Cor A1a/A1b**; **Thm A2** `f_{C2} ≤ 32/27` (`564 B`, upgrades R5 `1.185564` with zero slack, sharp in `ℂ⁴`).
   - **6 `ℂ³` deg-4 phase-free `16×16` matrix-SOS certs** (`215,040` `ℤ` eqs, `300` PD blocks) + read-only pinned R6 `cert_c2_exact_t1` (`57,344` `ℤ` eqs, `40` blocks) + **Cor A4** `6 sp2 + sr2 + 2 t3_re ≤ 8201/1000`.
   - **`ℂ³` theorems via elementary SOS + `[2/3, 2]` Bernstein + 3-case water-filling exact `Fraction` 3D B&B:** **Thm A3** `simple ≤ 0` (sharp `ε = 0`), **Thm A5s** `alt34 ≤ 0` (sharp `ε = 0`, twin-corner `4/45`), **Thm A5s2** `lam53 ≤ 0` (sharp `ε = 0`, `10/129`), **Thm A5 `pure28 ≤ 2/5`**, **Thm A5e** `exact31_noS ≤ 3/20`, **Thm A6** `exact31 ≤ 7/8`. **Thm A5 gives the new best universal `4×B` two-qutrit state bound:** **`Tr(G²) < 52826451/125000000 = 0.422611608`**, **`λ₁(G) < 577298187/10⁹ = 0.577298187`**, **`λ₃(G) > 89368479/10⁹ = 0.089368479`** (**`3.016×` R7**), **`s₃/s₁ > 108889237/250000000 = 0.435556948`**, strictly subsuming `(i)`, R6 `Thm C2`, and R7 `T5(4)` (trims **`> 34.21%`** of R5 `Thm S2`'s `(0, 0.261204)` window).
   - **Part B exact `ℚ / ℚ(i, √3)` geometry & Farkas barriers:** **Thm B0** (`81 = 9` interior [`7`-dim spectrahedron, `M9_k` eigs `(0, 1/4, 1/2)`] `+ 72` exposed boundary [unique Titov POVM `(2/3, 2/3, 2/3, 1)`, traceless `4H` eigs `(0, 4)³, (0, 6)`], Clifford transitive); **Thm B1a** (single `ℚ-SO(3)³` 4-basis matched on all `19` real `deg ≤ 6` invs + `H`); **Thm B1b** (`5` `ℚ-SO(3)³` 4-bases matched on all `33/33` [`31` nonzero] real `deg ≤ 8 + np` invs + `5` `H`); **Thm B2** (single Eisenstein-perturbed Hesse `(11+5i√3)/14` matched on all `20/20` complex `deg ≤ 6` Bargmann invs incl. `t3_im² = 470/9261` + `H` + `Z^a` 3-word orbit).
3. **`round8/m56_bounds/` (`rigidity4`) — `m = 5, 6` & General-`m` Zero-Slack All-`ℂ^d` SOS, Farkas Barriers, & Shared-Ray Exclusions (`exact`):**
   - **9 exact zero-slack all-`ℂ^d` SOS certs** (`150` SPD blocks, `61,296 B`): `fC2_m4 ≤ 32/27`, `c4_m4 ≤ 16/27`, **`Q11_16_m4 ≤ 1`** (upgrades R5 `17/25` to sharp `11/16`, `λ₃ > 0.001946468` in `ℂ³`), `M2_m5 ≤ 135/16`, **`sp2_m5 ≤ 1215/256 ⇒ Tr G² ≤ 9/16`**, **`c4_m5 ≤ 1215/256 ⇒ Tr G⁴ ≤ 81/256`**, `M2_m6 ≤ 144/5`, **`sp2_m6 ≤ 2304/125 ⇒ Tr G² ≤ 16/25`**, **`c4_m6 ≤ 2304/125 ⇒ Tr G⁴ ≤ 256/625`**.
   - **Thms E1–E5** (zero-calculus sharp `Spec-Odd` `W_{m, d₀}` for `p = 3, 5, 7, 9`, `ℂ³` sharp `c3_re ≤ C(m−1,3) + 1/8`, all-`ℂ^d` `λ₁ < (m−2)/(m−1)`); **11 exact `ℚ³` Farkas no-go barriers** (`72` Pythagorean witnesses, `7,317 B`); **Thms SR-1–SR-8** (incl. 1-line `2×2` Cayley–Hamilton qubit exclusion `SR-4`, `SR-7b` scoped strictly to `m = 6` after `#86 → #88`).
4. **`round8/synth_cont/` (`proj13`) — Skew-Orthogonality Dichotomy, Continuous Phase Families, & Continuous/Alternating Synthesis (`exact` + `negative search`):**
   - **Thm S1 (`exact`):** Bipartite `C₄`-freeness persists for all full-rank `G ≻ 0`, yet `3×3` zero counts jump `{0, 1, 4, 6} → {0, 1, 2, 3, 4, 5, 6}` (`15` invertible masks vs `4` unitary, explicit `ℚ` witnesses passing `G ≻ 0`, `(i)`, and `Thm C2`; `M₅(1/2)` passes `T5(k)` for all `k ≥ 2`; non-unitary `z = 4` kills `90/243` words vs unitary `65`).
   - **Thm S2 (`exact` over `ℚ(ω)[z, z⁻¹]`):** `F7(z)` (`z³ ≠ 1`) preserves all `21` distinct rays, `3` deg-7 & `12` deg-4 lines, and `5` trine POVMs covering `1,647/2,187` (`540` uncov, zero accidental zeros) identically in `z`; `Cab(z)` interpolates `Cabello 5×9` (`z = −1`) ↔ `Titov 4 MUBs` (`z = ω`).
   - **Continuous/alternating synthesis (`negative search`):** `409` runs (`102` Engine A proj + `81` Engine A POVM + `226` Engine B SAT zero patterns [`210` strict, `16` soft, `206` Heron, `116` skew `3×3` blocks, `656` restarts, `22` swaps]): **`0` alarms**.

**Environment:** Every claimed `exact` verifier and all four zero-shared-import independent audit scripts ran inside the sandbox on stock macOS `/usr/bin/python3 -B` (`Python 3.9.6`, standard library only, assertions enabled, no `-O`, concurrency `≤ 2`). All **`519 / 519` SHA-256** manifest entries verified `OK` (`448 / 448` frozen prior + `71 / 71` Round 8). Total negative controls rejected: **`307 / 307` built-in** + **`94 / 94` independent hostile CLI controls** = **`401 / 401`** (plus **`20 / 20`** `-O` / `PYTHONOPTIMIZE=1` CLI rejections).

---

## 1. Summary Matrix

| Track | Owner / Board Refs | Status | Author Exact Replay (`verify_all.sh`) | Independent Audit Script (zero shared imports) | SHA-256 | Built-in / Extra CLI Neg Ctrls | `-O` / `PYOPT` | Defects Found |
|---|---|---|---|---|---|---|---|---|
| `round8/synth_cont/` | `proj13` (`#79`, `#83`, `#84`) | **PASS** | `0.44 s` (cap `≤ 180 s`) | [`audit_synth_cont.py`](audit_synth_cont.py) (`3.76 s`) | `12/12 OK` | `38/38` + `10/10` | `2/2` | `0` (4 minor notes) |
| `round8/m56_bounds/` | `rigidity4` (`#81`, `#85`, `#86`, `#88`, `#89`) | **PASS** (after `#88`) | `14.19 s` (cap `≤ 180 s`) | [`audit_m56_bounds.py`](audit_m56_bounds.py) (`74.97 s`) | `10/10 OK` | `57/57` (`42+15`) + `22/22` (`11×2`) | `4/4` | **`3` resolved**, `0` open (2 minor notes) |
| `round8/hunt_alg_povm/` | `lib8to11` (`#78`, `#87`, `#89`) | **PASS** | `12.87 s` (cap `≤ 180 s`) | [`audit_hunt_alg_povm.py`](audit_hunt_alg_povm.py) (`36.85 s`) | `33/33 OK` | `161/161` (`99+48+14`) + `40/40` | `10/10` | `0` (2 minor notes) |
| `round8/c2_sos/` | `rigidity_c2` (`#80`, `#90`) | **PASS** | `86.49 s` (cap `≤ 180 s`) | [`audit_c2_sos.py`](audit_c2_sos.py) (`99.55 s`) | `16/16 OK` | `51/51` (`36+15`) + `22/22` (`11×2`) | `4/4` | `0` (2 minor notes) |
| **Total (4 tracks)** | — | **ALL PASS** | **`113.99 s`** | **`215.13 s`** (combined **`329.12 s`**) | **`71/71 OK`** (`+448` prior) | **`307/307` + `94/94` (`401/401`)** | **`20/20`** | **`3` resolved, `0` open** |

---

## 2. Disk & Replay Budget Compliance

| Track | `certs/` Bytes (exact) | `.json.gz` Bytes | Cert MiB | Track Cap | Track Total Bytes (`du -sh`) | Author Replay | Time Cap |
|---|---:|---:|---:|---:|---:|---:|---:|
| `round8/synth_cont/` | `0 B` | `0 B` | `0.0000 MiB` | `≤ 250 MiB` | `639,832 B` (`656K`) | `0.44 s` | `≤ 180 s` |
| `round8/m56_bounds/` | `68,613 B` (`2` `.json.gz`) | `68,613 B` | `0.0654 MiB` | `≤ 250 MiB` | `352,663 B` (`360K`) | `14.19 s` | `≤ 180 s` |
| `round8/hunt_alg_povm/` | `868,287 B` (`3` `.json.gz` + `1` `.json`) | `857,928 B` | `0.8281 MiB` | `≤ 250 MiB` | `7,582,928 B` (`8.4M`) | `12.87 s` | `≤ 180 s` |
| `round8/c2_sos/` | `197,546 B` (`9` `.json.gz`) | `197,546 B` | `0.1884 MiB` | `≤ 250 MiB` | `526,542 B` (`564K`) | `86.49 s` | `≤ 180 s` |
| `round8/verify/` | — (`4` audit scripts + `AUDIT.md`) | — | — | — | `284K` *(pre-`AUDIT.md`)* | `215.13 s` | — |
| **Total `round8/`** | **`1,134,446 B`** | **`1,124,087 B`** | **`1.0819 MiB`** | **every shard `≤ 0.38 MiB`** | **`10M`** | **`113.99 s`** (`329.12 s` w/ audits) | **well under all caps** |

Zero `__pycache__`, `.pyc`, `.pyo`, `.so`, `.dylib`, `.tmp`, or Mach-O binaries exist anywhere under `round8/`. Every trusted standalone verifier is AST-verified stdlib-only, has clean Round 8 headers, rejects duplicate JSON keys and `NaN`/`Infinity`/`-Infinity`, enforces strict `type(x) is int`, and rejects both `python3 -O` and `PYTHONOPTIMIZE=1`.

---

## 3. Per-Track Audits & Verified Claim Labels

### 3.1 `round8/synth_cont/` (`proj13`) — **PASS** (`#83`, `#84`)

- **Verified claim labels:**
  - **`exact`:** All `4` record games (`Cabello 5×9`, `F7 7×7`, `Real 5×11`, `Titov 4×12`) over `ℚ(√-3)` / `ℚ` with explicit `Fᵀ` Born rule (`72, 83, 104, 168` zeros, `0` uncovered, every Bob setting indispensable); **Thm S1** (symbolic cofactor identity, all `512` `3×3` binary masks → `15` invertible / `4` unitary with orthogonal realizations, all `7` Table §3.2 `ℚ` witnesses passing `G ≻ 0` + Heron `(i)` + `Thm C2`, `M₅(1/2)` `ℚ(√17)` `T5(k)` for all `k ≥ 2`, brute-force `243`-word single-Bob max-kill table `{0:15, 1:25, 4:65, 6:99}` unitary vs `{0:15, 1:25, 2:65, 3:76, 4:90, 5:90, 6:99}` skew); **Thm S2** over `ℚ(ω)[z, z⁻¹]` (`C(21,2) = 210` `F7(z)` pairs distinct iff `z³ ≠ 1`, `0` accidental `B5` zeros for any `z ∈ U(1), z³ ≠ 1` giving `1,647/2,187` covered / `540` uncovered identically, `Cab(z)` special points `z = −1, ω`).
  - **`numerical`:** `12/12` perturbed record recoveries, `6/6` analytic-vs-FD gradients, `mu_cut = 1e-9` source-order check in `round5/lib8to11/e57_exact_core.py`, `5/5` coplanarity Jacobians, `F7(δ)` (`13` angles) and `Cab(α)` (`7` angles) sweeps.
  - **`negative search`:** `409` total runs (`102` Engine A proj + `81` Engine A POVM + `226` Engine B SAT zero patterns [`210` strict `min s₃ = 0.001007`, `16` soft `max s₃ = 0.000625`, `0` weight/overlap collapses, `206` Heron, `4,782` proj `3×3` blocks (`903` with `z ∈ {2,3,5}`), `656` restarts, `22` swaps]): `0` alarms.
  - **`literature`:** Global minimum open at `5×9 = 45`.
- **Author replay (`bash round8/synth_cont/verify_all.sh`, `0.44 s`):** `12/12` SHA-256 OK, `2/2` `-O`/`PYTHONOPTIMIZE=1` rejected, `38/38` built-in negative controls rejected.
- **Independent audit ([`audit_synth_cont.py`](audit_synth_cont.py), `3.76 s`, zero shared imports):** Full replay of `4` record games, Thm S1 (`512` masks, reverse `Fraction` `LDLᵀ`, `243`-word kill table), Thm S2 (`ℚ(√-3)[z, z⁻¹]`, `210` pairs, zero accidental zeros), `mu_cut` source order, all `5` JSON receipts & `29/29` Engine B Table §7 rows reconciled, **`10/10` hostile CLI subprocess controls** rejected on unmodified `verify_synth_r8.py`.
- **Defects:** `0`.
- **Minor non-blocking notes:**
  1. Engine B Table §7 `best_max` / `best_rms` report per-batch all-pattern min rather than strict-only on `4` batches (`5x8_8out_varG`: max `0.409691` vs `0.892269`, rms `0.139796` vs `0.169135`; `warm_real5x8_varG`: max `0.362392` vs `0.420819`; `7x6_proj_varG_skew`: rms `0.149636` vs `0.156331`; `warm_tit4x11_varG`: rms `0.079305` vs `0.097856`); prose §7:172, 175–176 separates them cleanly.
  2. `engine_b_alt_r8.json["strict_thresholds"]` omits `"s3_min": 0.001` (enforced directly at `run_engine_b_r8.py:397`).
  3. `58/102` Engine A projective runs annealed to collapsed `n_rays = 3` (`6/81` POVM runs `n_rays ≤ 4`), all with `at_I3_in_W = False`.
  4. `REPORT.md:230` cites `--procs 3` for an offline synthesis script; exact verifier is single-process.

### 3.2 `round8/m56_bounds/` (`rigidity4`) — **PASS** (`#85`, `#86`, `#88`, `#89`)

- **Defects found on first pass (`#86`) & cleanly resolved (`#88`, ZERO `.json.gz` cert changes!):**
  1. `independent_verify_m56_ldl.py` accepted `5` hostile CLI bypasses (`fk_dummy_ray_povm` [appending 2 dummy rays with `M₀..M_{m-1} = 0`], `fk_bool_in_pmat`, `fk_empty_ub_mask`, `sos_9x_dup_cert`, `sos_swap_w_sp2_c4_m5`). Fixed with `EXPECTED_SOS`, `EXPECTED_FK`, `validate_vcols`, `len(rays) == len(povm) == m`, strict `3×3` `int` `pmat`, exact mask lengths, and `+5` regression negative controls (`10 → 15`).
  2. `verify_m56_bounds.py:1184–1203` standalone `(w_sp2, w_c4)` swap bypass (`sos_swap_w_sp2_c4_m5`). Fixed with `EXPECTED_SOS_SPECS`, `EXPECTED_FARKAS_SPECS`, strict `int` `Real 5×11` weights, and `+4` regression negative controls (`38 → 42`).
  3. `REPORT.md:206–208` `Cor. SR-7b` quantifier bug: double-weight-1 swap gives a `4`-tuple only for **`m = 6`** (`m = 4, 5` already `W = ∅`; `m ≥ 7` gives an `(m−2) ≥ 5`-tuple). Scoped strictly to `m = 6` (`y ≤ y*` and `I₃/3` exclusion stay all `m ≥ 4`); also clarified `ub = 0` (`d_l = 0`) on `T5`/`rank-2`/`I₃/3` Farkas barriers, defined `o₅ := (|0⟩,|0⟩,|1⟩,|1⟩,|2⟩)`, and clarified `E57 [0,1,2,4,5]` indices.
- **Verified claim labels:**
  - **`exact`:** Outcome merging `|B| → m` (`m = 5, 6` multi-hit witnesses); **Thms E1–E5** (zero-calculus sharp `Spec-Odd` `W_{m, d₀}` for `p = 3, 5, 7, 9`, `2 ≤ d₀ ≤ m ≤ 10`); **9 zero-slack all-`ℂ^d` SOS certs** (`cert_m56_sos_exact.json.gz`, `61,296 B`, SHA-256 `5b07e10b...`, `150` SPD blocks, max dim `16`, max `154` bits); **11 exact `ℚ³` Farkas no-go barriers** (`cert_farkas_barriers_q.json.gz`, `7,317 B`, SHA-256 `49bb3ba1...`, `72` Pythagorean witnesses); **Thms SR-1–SR-8** (w/ `SR-7b` scoped to `m = 6`); `9/9` live exact controls + `F7 7×7` + `4/4` excluded `E57` templates.
  - **`numerical`:** `results/m56_bfgs_audit_r8.json` (single-invariant BFGS + `m = 5` 4-term `c4` qubit separation & penalized `ℂ³` `λ₃` lift).
  - **`literature`:** Global `5×8` / `6×7` minimum remains open vs `5×9 = 45`.
- **Re-verified author replay (`bash round8/m56_bounds/verify_all.sh`, `14.19 s`):** `10/10` SHA-256 OK (both `.json.gz` byte-identical across `#88`), AST stdlib + zero-float, `4/4` `-O`/`PYTHONOPTIMIZE=1` rejected, `42 + 15 = 57` negative controls rejected, summary receipt exact diff OK.
- **Independent audit ([`audit_m56_bounds.py`](audit_m56_bounds.py), `74.97 s`, zero shared imports):** Reverse-ordered `Fraction` `LDLᵀ` + reconstruction on all `150` blocks, exhaustive `m!`-perm orbit checks (incl. all `248` `m = 6` orbits vs `6! = 720` perms), direct `S_m` integer-matrix eval on **all `9/9` certs** (incl. `sp2_m6, c4_m6`), `11/11` Farkas barriers via ordered-walk evaluator + rev-pivoted PSD (`m5_rank2_no_sadj` drops only `f_sadj`), complex `ℚ[i]` outcome merge & `SR-4` Cayley–Hamilton, `W_{m,d₀}` explicit powers, `2,400` adversarial complex fuzz tuples (`ℂ²..ℂ⁶`) + `200` non-diag complex `G` checks (`0` violations), **`22/22` (`11×2`) hostile CLI subprocess controls rejected on BOTH unmodified verifiers** (all `6` prior bypasses closed).
- **Minor non-blocking notes:**
  1. In numerical BFGS receipt, `c3_penalized_lam3_crossing_approx` prints `0.001887` (`f(0.001886) = +8.95×10⁻⁸ > 0`, `f(0.001887) = −4.19×10⁻⁷ < 0`, root `≈ 0.00188618`).
  2. `REPORT.md:28` states `~11 s` wall time (actual `14.19 s` after the extra regression controls added in `#88`).

### 3.3 `round8/hunt_alg_povm/` (`lib8to11`) — **PASS** (`#87`, `#89`)

- **Verified claim labels:**
  - **`exact`:** **New repository all-real `Peres-33 7×7 = 49` zero-error game over `ℚ(√2)`** (`certs/peres33_7x7_real_game_r8.json`, `10,359 B`; `49/49` exact Born win probs `== 1`, `2,187/2,187` fwd & `2,916/2,916` rev, `drop1 = [36]*6 + [48]`, exact classical max `48/49` across `6,377,292` deterministic strategies, `252` optimal Alice words, explicit witness `w = (0,0,0,0,1,1,1), b = [0,0,2,2,1,2,0]` losing only at `(2, 6)`); **`1,287` `ℤ[√2]` all-state certs** (`14` flagships + `1,273` `Peres-33` `empty_W`, `46,735` cuts, `1,409` PD evals, `Peres-33` `1,277/1,278` orbits = `23,815/23,816` [`99.9958%`], unique open orbit `== p7` `sz = 1`; `real5x11_alice5_m5` matched to `followup/real-analogue-game.json`); **`12/13` `ℤ[√-3]` flagship orbits = `123` configs (`49/50` specs, `0` `G`-splits; `1` `empty_W`, `2` cliques, `9` trees, `1,554` nodes, `1,122` word cuts, `174` Voronoi sym cuts, `1,306` `P`-leaves, `1,379` PD evals, `876` distinct `ℤ⁹` dual `M` tuples & `876` distinct prune contexts)**; exact `G432[216]` equivalence mapping `Fourier_multi_q6 [0,10,12,14,17,19,21] → F7 [0,10..15]`.
  - **`numerical` / `negative search`:** `6/6` positive/negative/`mu_cut` controls; `8,002` raw JSONL rows (`7,974` `comp=True`, `28` `comp=False` = `19` superseded `p7+k` + `9` `s2ext_p7_plus2 m=9` `kpart_refute`, `5` raw `p7+k` rows hitting `stop_lb = 4.02` all superseded); `27/27` exhaustive `comp=True` `p7+k` (`255` cfgs); `4/4` `res4` resolved using full `(dv, sr)` geometry; `604` non-max probes; `0` unresolved alarms.
  - **`literature`:** Cabello `5×9 = 45` & projective Peres-33 `7×9 = 63` baselines.
- **Author replay (`bash round8/hunt_alg_povm/verify_all.sh`, `12.87 s`):** `33/33` SHA-256 OK, `certs = 868,287 B` (`0.8281 MiB`, max shard `395,729 B`), `10/10` `-O`/`PYTHONOPTIMIZE=1` rejected, `99 + 48 + 14 = 161` built-in negative controls rejected.
- **Independent audit ([`audit_hunt_alg_povm.py`](audit_hunt_alg_povm.py), `36.85 s`, zero shared imports):** Full `ℚ(√2)` replay of `Peres-33 7×7 = 49` + exhaustive `6,377,292`-strategy classical optimum + `O(3, ℤ)` invariance; cyclic-`(1,2,0)` integer Bareiss PD on all `1,409` `ℤ[√2]` evals; reverse-`(2,1,0)` exact `ℚ(√-3)` Hermitian `LDL†` on all `1,379` `ℤ[√-3]` evals; `200` complex `Re(F)` projection fuzz trials; `mu_cut` AST order (`L378, L426 < L379, L427`); all `8,002` raw JSONL rows audited incl. nested `at_I` & `nonmax` dicts; **`40/40` hostile CLI subprocess controls across all `5` unmodified verifiers rejected**.
- **Defects:** `0`.
- **Minor non-blocking notes:**
  1. `verify_zsqrt2_r8.py` and `verify_zsqrt3_r8.py` accept `{"kind": ..., "entries": []}` printing `entries=0` (parity with Round 7; strictly rejected by both `independent_verify_*.py`, `verify_receipts_r8.py`, and `SHA256SUMS`).
  2. Dead `tree` branch unpacking typo at `verify_receipts_r8.py:610` (`mk, hi, cp` vs list `masks, Hs, cp`; unreachable on current data since both `ℤ[√2]` shards contain `0` trees).

### 3.4 `round8/c2_sos/` (`rigidity_c2`) — **PASS** (`#90`)

- **Soundness & `#82(c)` line-by-line audit (zero unproved corner reductions!):**
  - **All-stratum closure verified:** Checked every case of `rank(Ψ) ≤ 3` — interior `u_i > 0` (`Thm U2` `∂²/∂b₃² ≥ (c_sp − c_sab)(x²+y²+z²) + (c_sab/2)[(x−y)²+(y−z)²+(z−x)²] + c_sr(u₀²+u₁²+u₂²) ≥ 0`), coplanar `u₃ = 0` (`(1/4)Δ_{z_k} ≥ (c_sp − c_sab/2)(p²+q²) + (c_sab/2)(p−q)² + c_sr(u_i⁻²+u_j⁻²) ≥ 0`), double-zero `u₂ = u₃ = 0` (`3`-state CFS `2xy ≤ 1 − z`), `rank(Ψ) ≤ 2` (`2×4` Naimark lift choosing `v ∈ ker(V)` with `≥ 2` nonzero entries), and `M₃ = 0` self-contained CFS ONB discriminant factorization (`Δ = (s_r − 2∏r)(s_r + 2∏r) ≥ 0`, both roots in `[r₀₂², 1 − r₀₁²]`) + smooth closure `ṽ(ε) → v(δ) > 0` (`rank([v, e_i]) = 2` for all `10` patterns with `≥ 2` nonzero entries). **`Thm U2` is strictly gated to `c_sp ≥ c_sab ≥ 0, c_sr ≥ 0` and NEVER applied to `simple`, `pure28`, `exact31`, `alt34`, or `lam53`.**
  - **Phase-free `16×16` factor `-12` & Born `Re`-part sign verified:** Confirmed `-(12/24)(e^{iφ} C + e^{-iφ} Cᵀ) = −Re(e^{iφ} C)` both algebraically and by **direct exact `ℚ(i)` substitution** across all `6` `d4` certs and R6 `cert_c2_exact_t1`. Confirmed `E[sab] ≥ E[q4_re] = 3 Tr(G⁴)` (used only with `c_sab ≥ 0`), `E[sadj] ≥ 12(Tr G²)²` (`c_sadj > 0`, zero-prob terms drop identically even for rank-deficient `G`), `E[sr2] = 6 Tr(G²)`, `E[sp2] = 3(Tr G²)²`, `E[t3_re] = 4 Tr(G³)`, and convexity of all Born polynomials on `𝒟(ℂ³)` (incl. `A6`'s `474·(1/3) − 126 = 32 > 0`).
  - **Bargmann `deg ≤ 6` completeness verified:** Exhaustive Eulerian directed multigraph enumeration on `4` vertices (`deg ≤ 6`) gives **`19` `S₄`-only orbits `== 19` `S₄ × rev` orbits** (zero odd `Im(...)` `S₄`-invariants at `deg ≤ 6`; `B2`'s `20` entries span all `19` with `s_tri2 = t3_re2 + t3_im2` and `∑_{a<b} Im(f_a) Im(f_b) = −(diag_q4 − t3_pair_re)`).
- **Verified claim labels:**
  - **`exact`:** Secs 1–6 & 7a (`Thms A1, A2, Cor A1a/A1b, 6 d4 certs, pinned R6 cert_c2, Cor A4, Thms A3, A5s, A5s2, A5, A5e, A6, Sec 5 universal 4×B bounds & strict subsumption of (i)/C2/T5(4) + W_sep1/2, Thms B0, B1a, B1b, B2`, positive controls).
  - **`numerical`:** Sec 7b supplemental `2,800`-tuple fuzz, `results/part_a_audit_r8.json` (16-target all-stratum BFGS, `b₃` non-convexity demo, `120/120` rank-1 vertex conjecture probe), `results/part_b_search_r8.json` (`Cabello_real` `deg ≤ 6` separation, margin `+2.693718×10⁻³`, kills `499/500` random `SO(3)³` 4-bases), and open sharp conjectures (`pure28 ≤ 0`, `exact31 ≤ 0` on `(2, 3]`, `6 sp2 + sr2 + 2 t3_re ≤ 8`).
- **Author replay (`bash round8/c2_sos/verify_all.sh`, `86.49 s`):** `16/16` SHA-256 OK, `9` certs `= 197,546 B` (`0.1884 MiB`), `4/4` `-O`/`PYTHONOPTIMIZE=1` rejected, `verify_c2_sos_r8.py` (`37.73 s`, `36/36` neg ctrls, archived receipt match), `verify_c2_sos_r8_indep.py` (`48.36 s`, `15/15` neg ctrls).
- **Independent audit ([`audit_c2_sos.py`](audit_c2_sos.py), `99.55 s`, zero shared imports):**
  - `16/16` R8 + `448/448` prior SHA-256 + `RESULTS[:48567]`/`HANDOFF`/`cegar`/R6 pin OK; AST stdlib-only & `4/4` `-O`/`PYTHONOPTIMIZE=1` rejected.
  - **3rd distinct PD pivot ordering (center-out alternating exact `Fraction` `LDLᵀ` + full `Pᵀ L D Lᵀ P == M` reconstruction)** on **all `345` blocks** (`5` all-`ℂ^d` + `300` `d4` + `40` R6); all `13,122 + 272,384 = 285,506` exact `ℤ` equations verified.
  - **Direct substitution evaluation:** `16` unnormalized `ℤ` tests on `A1, A2` (`≥ 0` per block) + **`7×` exact `ℚ(i)` direct evaluations on all `6` `d4` certs & R6 `cert_c2` (`8,160` individual Hermitian PSD quadratic forms ALL `≥ 0`, summing identically to `24 D · lcm · rhs_direct`!)**.
  - Foundations/`U1a` 8-sq/distinct `(5,12,13)` Naimark lift, direct `U2 b₃` endpoint test (`0/200` positive-coeff fail vs **`174/200` `simple` `-sr2` fail**), Bernstein `[2/3, 2]`, twin-corner SOS (`4/45, 10/129`), polygon extreme-point completeness (`9 == 13` cands), **`5/5` independent weighted widest-edge priority 3D `Fraction` B&B** (`alt34≤0: 6,353b`, `lam53≤0: 27,139b`, `pure28≤2/5: 32,753b`, `exact31_noS≤3/20: 22,113b`, `exact31≤7/8: 30,397b`) + over-tight rejection (`pure28 ≤ 1/4`).
  - Born averaging (rank-2 `diag(0.6, 0.4, 0)` & non-diag complex `G`), `9/9` exact theorem brackets (incl. `A4, A6, A2`), subsumption + `W_sep1/2`, Hesse `B0` + `B1a/B1b/B2` replay with **explicit exact `ℚ(i, √3)` Naimark rank-1 POVM matrices `M_k = P_{v^⊥}|e_k⟩⟨e_k|P_{v^⊥}` verified for every `B2` tuple (`17/17`)** + `Cabello_real` margin reconciled.
  - **`5,000` adversarial complex fuzz tuples** (`3,200` `ℂ²/ℂ³` across `8` strata [`max = −0.03672`], `800` `ℂ⁴/ℂ⁵` all-`ℂ^d`, `1,000` arbitrary non-antidistinguishable `ℂ³` `sr2 ≤ 2`): **`0` violations**.
  - **`22/22` (`11×2`) hostile CLI subprocess controls rejected on BOTH unmodified verifiers** (plus `21/21` Farkas mutations rejected by `verify_c2_sos_r8.py`).
- **Defects:** `0`.
- **Minor non-blocking notes:**
  1. `REPORT.md:14` executive-table cell prints `` `λ₃ > 0.045706519` (`> 1.54×` R7 in **all `ℂ^d`**!) ``. Precisely, `Thm A1` (`2 sp2 + sr2 ≤ 4`) and `Tr(G²) < 0.457427109` hold in **all `ℂ^d`**, whereas the eigenvalue deduction `λ₃(G) > 0.045706519` (`λ₁ < 0.620960147`, `s₃/s₁ > 0.306416034`) applies on the **two-qutrit (`ℂ³`)** simplex (as `REPORT.md` §4 L117, L124 states; in `ℂ⁴`, `diag(0.54, 0.40, 0.03, 0.03)` satisfies `6(Tr G²)² + 6 Tr G² < 4` with `λ₃ = 0.03 < 0.0457`). Same context applies to the `Scope = all ℂ^d` tags in Table §4 (`L131, L133`).
  2. While `verify_c2_sos_r8.py` rejects `21/21` Farkas schema/semantic mutations, `verify_c2_sos_r8_indep.py` accepts purely benign schema/metadata-only mutations on `cert_farkas_barriers_r8.json.gz` (negative Python list wraparound on `B2` `hesse` word index `hb[x][-1] == hb[x][2]`, trailing extra elements in `B2` `tuples_desc` lists, `feat_names_33` string edits, and untyped informational metadata `n_non_antidist_words`/`max_tau_approx`). Zero mathematically invalid certificates pass either verifier, and all are strictly rejected by `verify_c2_sos_r8.py` and `SHA256SUMS`.

---

## 4. Protected-Path Integrity & Cross-Round Status

Verified across all four independent audit scripts (`RESULTS.md` pinned by its exact `48,567`-byte Round 7 prefix SHA-256 so an append-only `## 10. Round 8 update` preserves compatibility):
- `followup/SHA256SUMS`: `12 / 12 OK`
- `round3/SHA256SUMS`: `8 / 8 OK`
- `round4/{proj13,lib8to11,rigidity4}/SHA256SUMS`: `111 + 37 + 13 = 161 / 161 OK`
- `round5/{proj13,lib8to11,rigidity4}/SHA256SUMS`: `49 + 46 + 16 = 111 / 111 OK`
- `round6/{proj13,lib8to11,rigidity4,rigidity_c2}/SHA256SUMS`: `51 + 35 + 17 + 19 = 122 / 122 OK`
- `round7/{real2,hybrids,fourier7,t5_step6}/SHA256SUMS`: `11 + 12 + 7 + 4 = 34 / 34 OK`
- `round8/{synth_cont,m56_bounds,hunt_alg_povm,c2_sos}/SHA256SUMS`: `12 + 10 + 33 + 16 = 71 / 71 OK`
- **Total checksummed files:** **`519 / 519 OK`** (`448` frozen prior + `71` Round 8).
- `RESULTS.md`: `48,567 B` (untouched), SHA-256 `d2e2281b596294f51ac25995079dc8fe69e1695a71b654c51791adf8c8121b80`.
- `HANDOFF.md`: `27,349 B` (untouched), SHA-256 `bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7`.
- `nonmax/results/cegar_B8_state.json`: `ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c` (`OK`).
- `nonmax/results/cegar_P4B11_state.json`: `4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4` (`OK`).

---

## 5. Remaining Open Items

1. **Global PC-1816 minimum (`literature`):** Still **OPEN** at `5 × 9 = 45` (Cabello complex; repository all-real record tightened `5×11 = 55 → 7×7 = 49` via `Peres-33` over `ℚ(√2)`). Global shapes `5×8`, `6×7`, `4×10`, `4×11`, `6×6`, `5×7` remain open over unrestricted states and arbitrary finite complex POVMs.
2. **Round 8 residual exact certification targets:** `Peres-33 p7` (`1/1,278` orbit, `K = 6` refuted numerically at `I₃/3` + `12/12` non-max; all-state `ℤ[√2]` cert open) and `mubf6_75_m7` (`1/13` `ℤ[√-3]` flagship orbit, `K = 6` refuted numerically in `12` nodes; all-state cert open).
3. **Round 8 open Part A sharp conjectures (`numerical` only):** Sharp `pure28 ≤ 0` and `exact31 ≤ 0` on `s ∈ (2, 3]` (proved `≤ 2/5` and `≤ 7/8`), sharp `6 sp2 + sr2 + 2 t3_re ≤ 8` (proved `≤ 8201/1000`), and universal complex rank-`≤ (1,1,1,1)` sufficiency for 4-state `ℂ³` antidistinguishability (`120/120` probes).
4. **Global Hesse 4-basis uniqueness conjecture:** Local isolation + `Thm C6-U3` are exact, and `Thm A5` trims `> 34.21%` of R5 `Thm S2`'s single-shared-ray window to `λ₃ ∈ (0.089368479, 0.261204)`; arbitrary non-MUB quadruples over `U(3)⁴` remain open (and `Thms B1a/B1b/B2` prove single-word `deg ≤ 6` complex Bargmann and `deg ≤ 8 + np` real Born-averaged linear inequalities cannot settle it globally).
5. **Prior-round partial exact library sweeps & projective `R = 18` (`D = 2`):** `E57 m = 8` (`346/1,089` orbits), `E57 m = 9..11` tails, `77` `E57 m = 7` non-max orbits, `23` `Z6c` classes, `23` Fourier phase-copy orbits, `68` R2 §5.1 configs, `5` numerical `W = {I₃/3}` configs, and unconditional projective `R = 18` (`D = 2`).
6. **Round 8 integration (awaiting coordinator assignment):** Top-level `round8/verify_all.sh`, `round8/README.md`, and append-only `## 10. Round 8 update` to `RESULTS.md` (preserving `RESULTS.md[:48567]` SHA-256 `d2e2281b...`).
