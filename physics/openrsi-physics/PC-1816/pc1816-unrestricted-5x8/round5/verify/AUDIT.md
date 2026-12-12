# PC-1816 · Round 5 Independent Skeptic Audit (`round5/verify/AUDIT.md`)

**Historical prefix receipts.** The original replay hashes below identify the round as recorded. After the round 12 amendments, the `RESULTS.md` prefix is `[:22764]` = `8eccbadbc68472c8db1f72f983bdb6d761420e0b5a42217cc829e480a4b3b5f0`. [Amendment record](../../round12/amendments.json)

**Overall verdict:** **PASS** across all three Round 5 tracks (`proj13`, `lib8to11`, `rigidity4`), after resolving one genuine labeling defect (`R3_cab` "`O_Cabello`" misnomer), one unserialized single-sample citation, and two defensive `require(...)` guards in `round5/rigidity4/` (`#33` → `#34`, zero certificate rebuilds). **The global PC-1816 minimum question product remains OPEN** (current record: Cabello's `5 × 9 = 45`, `literature`; real `5 × 11 = 55` in `followup/`). All protected paths (`followup/`, `nonmax/results/cegar_*.json`, `round3/`, `round4/`, `RESULTS.md`, `HANDOFF.md`) are untouched and verified by SHA-256.

**Environment:** Every claimed `exact` verifier and all three zero-shared-import independent audit scripts ran inside the sandbox on stock system `python3 -B` (`Python 3.9.6`, standard library only, assertions enabled, no `-O`, concurrency `≤ 2`). All **`292/292` SHA-256** manifest entries verified `OK` (`181/181` prior protected + `111/111` Round 5). Total negative controls rejected: **`133/133` built-in** + **`52/52` independent hostile controls**.

---

## 1. Summary Matrix

| Track | Board Refs | Status | Exact Verifier Replay (`python3 -B`, 3.9.6 stdlib) | Independent Audit Script (zero shared imports) | SHA-256 | Defects Found |
|---|---|---|---|---|---|---|
| `round5/proj13/` | `#25`, `#26` | **PASS** | `bash round5/proj13/verify_all.sh` (`108.94 s`, `3/3` cores, `26/26` LRAT proofs, `7/7` `ℤ³` witnesses, `59/59` neg ctrls, `-O` rejected) | [`audit_proj13.py`](audit_proj13.py) (`66.78 s`, full LRAT replay, `24/24` hostile ctrls) | `49/49 OK` | `0` (4 minor notes) |
| `round5/lib8to11/` | `#27`, `#28` | **PASS** | `bash round5/lib8to11/verify_all.sh` (`~13 s`, `9/9` bundles double-verified in `ℤ[√-3]` & `ℤ[ω]` `LDLᵀ`, `34/34` neg ctrls, `3/3` `-O` rejected) | [`audit_lib8to11.py`](audit_lib8to11.py) (`6.43 s`, 3rd PD method `6×6` Bareiss, `17/17` hostile ctrls) | `46/46 OK` | `0` (2 minor notes) |
| `round5/rigidity4/` | `#32`, `#33`, `#34` | **PASS** (after fixes) | `bash round5/rigidity4/verify_all.sh` (`~128 s`, `4/4` verifiers, `40/40` neg ctrls, `4/4` `-O` rejected) + post-fix replay of updated `verify_hesse_povm_local.py` & `verify_real4d_global.py` (exit `0`, `20/20` neg ctrls) | [`audit_rigidity4.py`](audit_rigidity4.py) (`1.48 s`, `105/105` `Fraction` `LDLᵀ`, `11/11` CLI hostile ctrls) | `16/16 OK` | **`1` resolved** (+1 report fix, +2 guards) |

---

## 2. Track Audits & Verified Claim Labels

### 2.1 Track `proj13` (`round5/proj13/`) — **PASS**

- **Verified claim labels:**
  - **`exact` (`|Φ₃⟩`, projective-both-sides over `ℂ³`):**
    - **Unconditional KS / projective PT ray bound `R ≥ 17`** (no distinct-basis assumption, allowing repeated bases and `A_x = B_y`): exact peeling induction (`deg(v) ≥ 3`, every vertex in `≥ 1` triangle, base cases `R ∈ {1, 2}`) + `14` pure-RUP LRAT proofs `ks_uncond_R03..R16.json.gz` (`806,872` steps, `3,451` kept exact lemmas, `127,803,216 B`).
    - **Minimum rays `R_min(k)` for `k` pairwise distinct ONBs in `ℂ³`:** `12` pure-RUP LRAT proofs `onb_k07_R12..onb_k13_R19.json.gz` (`245,986` steps, `308` kept exact lemmas, `77,786,854 B`) + `7` exact `ℤ³` ONB witnesses (`results/exact_onb_witnesses_Z3.json`), proving **two-sided exact `R_min(7) = 13`, `R_min(8) = 15`, `R_min(9) = 16`, `R_min(10) = 17`** (identically over `ℝ³` and `ℂ³`), and **`18 ≤ R_min(11) ≤ 19`**, **`18 ≤ R_min(12) ≤ 20`**, **`20 ≤ R_min(13) ≤ 22`**. Corollaries for distinct-per-party `5×8` and `6×7`: `R ≥ 20` when `|A ∩ B| = 0` (`k = 13`) and `R ≥ 18` when `|A ∩ B| = 1` (`k = 12`).
    - **3 new pure-orthogonality `ℂ³` core certs:** `r5_onb_pack_mlp_15v_27e.json` (`rhs = -5000`), `r5_onb_pack_mlp_16v_28e.json` (`rhs = -5000`), `r5_onb_pack_regamma_sdp_17v_33e.json` (`spd = 1`, `rhs = -1,498,471`).
    - Built-in checks: 4-basis 10-ray `ℤ[i]` SOS lemma, `5×8` shared-ray necessity (`max₀ = 25, max₁ = 65 ⇒ ∑ E(a,b) ≥ 2`), Reiman `C₄`-free bounds (`k = 7..13`), exact `ℤ[ω]` E57 & Cabello `5×9` positive controls, exact per-model blocking of `228/228` sampled CEGAR proposals (`70` for `5×8`, `158` for `6×7`, `lm_tested = 0`).
  - **`numerical` / `negative search`:** Budgeted slot-based cube-and-conquer CEGAR sweeps (`5×8` and `6×7` hit `TIME_LIMIT`, remain **OPEN**); high-`R` algebraic & Fourier template searches (`7,110` alg lib, `2,160` Fourier, `468` `Cabello5+1`, `750` `H₃`, exhaustive Peres-33 `4,368` `m=5` & `8,008` `m=6`, `900` Peres-57; `0` games beating `5×9`).
  - **`literature`:** Cabello `5×9 = 45` (`R = 33`); published `ℝ³` SAT+CAS KS bound `R ≥ 24`.
- **Independent checks ([`audit_proj13.py`](audit_proj13.py), `66.78 s`):**
  - `49/49` SHA-256 verified; `python3 -O` rejected (`rc = 1`).
  - **Independent flat-array trail LRAT replay of all `26/26` proofs** (`1,052,858` steps, `3,759` lemmas, `205,590,070 B`, `55` core refs = `32 + 23`, in `65.18 s`); verified `ks_uncond_R16` 4-leaf split `[4,5] (90,727/691)`, `[4,-5] (304,457/895)`, `[-4,5] (1/0)`, `[-4,-5] (264,076/844)` with `lit 4 = (0,4), lit 5 = (0,5)` and all `26` exact compressed byte sizes match `REPORT.md`.
  - Exact `Fraction` `LDLᵀ` + from-scratch monomial dictionary on all `3/3` R5 cores; verified pairwise non-isomorphic to each other and to all `65` Round 4 cores; `0` **non-injective** graph homomorphisms into `E57` (`57v/174e`, built over `ℤ[√-3]`) and `Peres-33` (`33v/72e`, built over `ℤ[√2]`); `100%` edge-drop rejection across every edge of all 3 cores.
  - All `7/7` `ℤ³` witnesses verified orthogonal/non-collinear and canonicalized to satisfy every clause of `onb_pack` CNF (`include_star = False` and `True`). Cabello `5×9` (`33v/78e/14t`) proven `01`-uncolorable by independent backtracking and satisfies `ks_uncond` CNF (`include_star = False` and `True`).
  - Exhaustive truth-table checks of `Sinz ≥ k` (`n ≤ 7`), reduced lex-leader (`100` perms × `64`), and ordered `5×8` shared-ray counts (`max₀ = 25, max₁ = 65`).
  - `24/24` extra hostile negative controls rejected (including CLI forged filename `≠ tag` and core `label ≠ filename`).
  - Full JSON reconciliation (`control_5x9_r5.json`, `control_positive_libs.json`, `certs_r5_audit.json`, `summary_*.json`, `algebraic_game_hunt.json`, `algebraic_bonus_h3_peres.json`).
- **Minor precision notes (no soundness defect, no label invalidation):**
  1. At `|Φ₃⟩`, `R` in `ks_uncond` (`R ≥ 17`) counts distinct rays in the **steered / conjugated-Bob union `|A ∪ B*|`**, since `p(a,b) = (1/3)|⟨a|b*⟩|² = 0 ⇔ a ⊥ b*` (for non-self-conjugate ray sets, unconjugated `|A ∪ B|` could be smaller).
  2. Complete-triple KS convention: `ks_uncond` forbids 01-colorings of complete orthogonal triples contained in `S`, which is exact for projective-both-sides PT games because every measurement is a complete ONB.
  3. `verify_round5.py:446` silently treats explicit `Z_M: None` as `Z_M = 0` (sound, never admits an invalid proof), whereas `REPORT.md:28` states optional list fields raise `CertError` on `None` (all 7 `get_opt_list` fields do raise `CertError`).
  4. `r5_onb_pack_regamma_sdp_17v_33e.json` (`spd = 1`, `rhs = -1,498,471` with `Z_M`) is already linearly refuted by `alpha + beta` alone (`rhs = -185,434 < 0` with `Z_M = 0`).

### 2.2 Track `lib8to11` (`round5/lib8to11/`) — **PASS**

- **Verified claim labels:**
  - **`exact` (all pure/mixed two-qutrit states incl. rank-deficient `G`, all arbitrary finite complex opposing POVMs):**
    - **9 unified `ℤ[√-3]` certificate bundles** (`6,071,175 B`), covering **`955` direct symmetry orbits** = **`250,816` direct configs** (`798 empty_W + 25 clique + 132 tree`, `66,231` tree nodes; `126` live orbits using `654` exact stabilizer Voronoi cuts across `G432` order `432` and `Stab(Titov-12)` order `108`). Includes `132` `E57 + Titov` hybrid orbits (`6,478` direct configs, `K = 4`, all `21` Titov rays embedded inside `E57`).
    - Flagship `E57 m = 8` orbit `[11, 12, 14, 15, 16, 17, 19, 20]` (`orbit_size = 3`): exact all-state `min ≥ 6` zero-branching `6`-clique (`13` word cuts + `20` exact Voronoi cuts).
    - **Downward monotonicity coverage (`E57`, excluding `cab9`):** `m = 7` bonus `132,669` (`77.79%`); `m = 8`: `640` orbs / `189,804` (`59.36%`); `m = 9`: `486` / `155,955` (`31.35%`); `m = 10`: `190` / `57,612` (`8.91%`); `m = 11`: `24` / `4,140` (`0.59%`). Totals: **`m = 8..11`: `1,340` orbs / `407,511` R5-only (`18.79%`)**, **`407,711` R3+R5**; **`m = 7..11`: `540,180` R5-only / `540,380` R3+R5**.
    - All 9 bundles double-verified by `verify_e57_allstate_zsqrt3.py` (`ℤ[√-3]` Sylvester) and zero-shared-import `independent_verify_zw.py` (`ℤ[ω]`/`ℚ(ω)` Hermitian `LDLᵀ`), plus `reconcile_results.py`.
  - **`numerical` / `negative search`:** Rigorous CG pricing (`run_cg_rigorous`, fixing Round 4's `mu_cut` ordering), `864/864` non-maximal state probes (`comp=True` vs `comp=False` separated, outer-relaxation catch `[1,3,4,7,10,11,13,16,17]`), `52` extra configs, `tail_resolutions.json` (`4` `m=10` + `3` `m=9` exact `empty_W` upgrades), and hybrid screen (`0` games beating `5×9`).
- **Independent checks ([`audit_lib8to11.py`](audit_lib8to11.py), `6.43 s`):**
  - `46/46` SHA-256 verified; `3/3` scripts reject `python3 -O`.
  - **Third PD method (`6×6` real symmetric exact integer Bareiss on `[[A, -3B], [3B, 3A]]`)** verified **all `17,794` Hermitian `M` matrices** across all `9` `.json.gz` bundles (`1.49 s`). Verified `K = 5` for `m = 8`, `K = 4` for `m = 9..11` and all `132` hybrid entries, flagship `[11,12,14,15,16,17,19,20]` (`sz=3`, `6`-clique, `13+20` cuts), and `8of9+T[3]` (`333` tree nodes).
  - Exact `E57` ray/basis match against `search/e57_search.py`; independent exact De Morgan cover checks (`Titov-12` vs Hesse-4: `0/81`; `followup/real-analogue-game.json` reversed vs 5 Alice bases: `0/243`).
  - Independent `G432` orbit & downward-monotonicity replay matching `REPORT.md` §2.1 verbatim.
  - Confirmed `run_cg_rigorous` source order in `e57_exact_core.py:1091-1092` (`mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)` strictly precedes `msum = float(mu.sum())`).
  - `17/17` extra hostile controls rejected cleanly on **both** `verify_e57_allstate_zsqrt3.py` and `independent_verify_zw.py`.
  - Full reconciliation of §§2.2, 3.1 (`864/864` probes), 3.2 (`52` configs), §4 hybrid breakdowns, and `tail_resolutions.json`.
- **Minor precision notes (no soundness defect, no label invalidation):**
  1. `reconcile_results.py` does not itself assert `d["K"] == 5` (`m=8`) / `4` (`m=9..11`) or `e["K"] == 4` on hybrid entries; checked directly on all 9 pinned bundles by `audit_lib8to11.py` (and printed by `verify_e57_allstate_zsqrt3.py`).
  2. Exact `round3/` corollary overlap: `594/702` (`m=10`) and `2,925/2,925` (`m=9`) of `round3/`'s `3,627` corollary configs are already inside Round 5's unrelated exact certs, leaving **`+108` net new at `m=10`** and **`+0` at `m=9`** (`92 + 108 = +200` total above R5-only).

### 2.3 Track `rigidity4` (`round5/rigidity4/`) — **PASS** (after `#33` → `#34` fixes)

- **Defects & hardening caught in `#33` and verified resolved in `#34` (zero cert rebuilds):**
  1. **`R3_cab` "`O_Cabello`" misnomer (`REPORT.md:146`, `verify_real4d_global.py:11,217`, `build_real4d_cert.py`):** Fixed basis with unnormalized columns `(1,1,1), (1,-1,0), (1,1,-2)` (norms² `3, 2, 6`, fourth moment `∑ O_{ij}⁴ = 4/3`, Helmert/trigonal basis containing a `0` entry) was mislabeled `O_Cabello`, whereas Cabello's optimal matrix (`#23` / R4 Thm C3 / `followup/real-analogue-game.json`) is `(1/3)[[1,-2,-2],[2,-1,2],[2,2,-1]]` (`∑ O_{ij}⁴ = 11/9`). The proved exact 3D theorem `W({I, O_trig, O, D_1 O}) = ∅` is 100% sound. **Resolved:** renamed prose/docstrings to `O_trig` (zero `O_Cab` references remaining), kept JSON key `"R3_cab"` untouched for cert compatibility, added explicit `assert fourth_mom == Fraction(4, 3) and fourth_mom != Fraction(11, 9)` in `verify_real4d_global.py:227-228`.
  2. **Unserialized sample vector (`REPORT.md:98`):** Removed explicit single sample `u = [0.0404, 0.0566, 0.1001, 0.9925]` and clarified that `results/c2_4outcome_audit.json` archives only the `n_samples = 60` aggregate (`min_val`, `max_val`, `max_excess_over_1`).
  3. **Two defensive `require(...)` guards added in `verify_hesse_povm_local.py`:**
     - `L939` (Thm A-R5): `require(m_neg_ub >= 0 and mu_blk_ub >= 0 and m_neg_ub <= mu_blk_ub, ...)` (`0.293 ≤ 0.632`).
     - `L1361-1366` (Thm P-R5 `cph2`): machine-checked `sin2_phi_ub < 1` and `2*(1-3*eps_b^2)*(1-st_ap^2) <= (1-eps_b^2)*alpha_lb_fine*(1+cosphi_lb)` at `den = 10⁹` (`rat_sqrt_floor` truncation at `10⁶` exceeded `eps_b² ≈ 2.2e-7`; conservative `alpha_lb` at `10⁶` kept unchanged).
- **Verified claim labels:**
  - **`exact` (all pure/mixed states incl. rank-deficient marginals, all arbitrary finite complex opposing POVMs):**
    - `verify_universal_4state.py` + `cert_ppt18_cuts.json` (`15,708 B`): **Thm U1a** (4-line SOS in `ℚ[s]`: `a+b ≤ 1`, `a+b+c ≤ 4/3`, `5∑a²+3∑ab ≤ 5`, `λ₁ < 0.644225` in all `ℂ^d`); **Thm U1b** (`7` exact 3-way PPT cuts = `105` Bareiss SPD integer blocks: `α = 17/25 ⇒ 75(Tr G²)² + 51 Tr(G⁴) ≤ 25`, **`λ₁(G) < 0.635337`**, **`λ₃(G) > 0.001247`** excluding all `rank(G) ≤ 2` via `201/200 > 1`; `α = 11/16 ⇒ λ₁(G) < 0.634640`; `α = 1 ⇒ f_{C2} ≤ 693166759/584672400 ≈ 1.185564`); **Thm U2** (4-Heron-triangle separate-convexity reduction to rank-1 `(1,1,1,1)` on `rank(G) = 3, u_i > 0`); **Thms S1, S2, S3** (shared-ray exclusions: `28/9 > 3`, `λ₃ < 0.261204` / `11/9 > 1`, `17/9 > 16/9`). `10/10` neg ctrls.
    - `verify_hesse_povm_local.py` (`ℚ(√3)[i]`): **Thm A-R5** (Procrustes 24D, `C_err = 0`, `L_Kᵀ L_K = 27 I₁₆`, `ρ_A = 23/500`, **unaligned projector `d₀ = 187/10000 = 0.0187`**, `18.7×` Round 4); **Thm B-R5** (6D `{M₀, M₁, M₂, B₃}`, 28 exact `ℚ(√3)` LP duals, rank-2 trace sharpening, **`ρ_{B3} = 8/125 = 0.0640`**); **Thm P-R5** (all finite outcome counts, all effect ranks `1,2,3`, `w_min = 0`: cluster radius **`δ₀ = 33/50000 = 0.00066`**, `C_quad · q_ap = 0.9818 < 1`, split-ray cusp Corollary P-split `c_lin = 0.023955` at `‖H₀‖_F = 2`). `10/10` neg ctrls.
    - `verify_real4d_global.py` + `cert_real4d_global.json.gz` (`1,685,169 B`, pure `ℤ`/`Fraction`): `W = ∅` globally for `R3_cab` (3D Helmert `O_trig`, `582` D / `579` certs), `R4_d1` (`1,078` D / `1,050`), `R4_cyc` (`2,946` D / `2,890`), `R4_zy_diag` (`9,912` D / `9,600`) — total `14,518` D-leaves / `14,119` unique certs. `10/10` neg ctrls.
    - `verify_complex4d_global.py` + `cert_complex4d_global.json.gz` (`3,842,022 B`, `ℤ[√3][i]` + `ℚ[i]`): 5-line Lemma MUB3 + `C3_OM3` (`w1`: `299` H / `8,684` D / `7,814` certs; `x1`: `575` H / `11,662` D / `10,254` certs; unique viable `O M₃ ~ M₃` at `G = I/3`, all `874` H-leaves inside Thm B-R5 `ρ_{B3} = 0.0640`) + `C4_dsym_SO3` (`W = ∅`, `6` X / `900` D / `898` certs). `10/10` neg ctrls.
  - **`numerical`:** 4-outcome `ℂ³` `f_{C2} ≤ 1` and `simple`/`pure28`/`exact31` audit (`results/c2_4outcome_audit.json`, `900` Heron BFGS + `800` Stinespring BFGS + `60` 16×16 real PPT + `15` 32×32 complex PPT; exact proof remains **OPEN**).
  - **`negative search`:** Logged Stinespring POVM search (`results/povm_search_r5.json`, `17` families, `136` restarts, `124/136` strict-valid, FD grad `rel_err = 5.50e-5`, Hesse control `2.70e-11`, `8`-pt split-ray cusp curve, tetrahedron & rank-2 controls) and joint `4×10`/`4×11` search (`results/joint_4x10_11.json`, `5` configs, `0` viable, `best_strict τ_F ≥ 0.032897`).
- **Independent checks ([`audit_rigidity4.py`](audit_rigidity4.py), `1.48 s`, zero shared imports):**
  - `16/16` SHA-256 verified; `4/4` verifiers reject `python3 -O`; `0` stale `O_Cab` references; verified `R3_cab` fourth moment `= 4/3` vs Cabello `11/9`.
  - Independent exact `Fraction` `LDLᵀ` on all `105/105` PPT integer matrices (`0.08 s`); `200` random complex Hermitian `G > 0` checks of Thms S1 & S3; exact `G = diag(1/2, 1/2, 0) ⇒ 201/200`.
  - Independent exact `den = 10⁹` check of `cph2` + `2,000` adversarial phase-alignment triples (`max ratio = 1.00000033 ≤ 1.00000110`); `A-R5` `m_neg ≤ mu_blk` & `B-R5` rank-2 trace checks.
  - Exact rational volume-sum checks `vol == root_vol` on all `4` real and `3` complex trees, exact leaf/cert counts matched to `REPORT.md`, `5,000`-sample `2O` quotient & `C4_dsym_SO3` `mod π/3` coverage, direct all-corner PSD checks (`4 × 60` real D-leaves, `3 × 50` complex D-leaves) and all-corner `‖U₃ - I‖_F ≤ 0.064` checks (`2 × 40` H-leaves).
  - **100% row-by-row JSON reconciliation** of `c2_4outcome_audit.json`, `povm_search_r5.json` (`17/17` families + FD check + `8`-pt cusp + `4` controls), and `joint_4x10_11.json` (`5/5` configs).
  - `11/11` extra hostile CLI negative controls rejected (`verify_real4d_global.py` & `verify_complex4d_global.py`: root D-leaf, key-swaps, missing family keys, `bool` `root_den`, invalid root & post-split `X` prune, `bool` & duplicate in H-leaf `perm`).
- **Minor precision note:** In Corollary P-split (`REPORT.md:133`), `c_lin / 2 = 0.011977` is the exact leading linear slope in `‖H‖_F = 1` normalization (`‖H_g(U)‖_F = 2 + O(s̃)` adjusts only the `O(s̃²)` term).

---

## 3. Protected-Path Integrity

All prior protected manifests and baseline files match verbatim (`181/181` prior + `111/111` Round 5 = **`292/292 OK`**):
- `followup/SHA256SUMS`: `12/12 OK`
  - `nonmax/results/cegar_B8_state.json`: `ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c`
  - `nonmax/results/cegar_P4B11_state.json`: `4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4`
- `round3/SHA256SUMS`: `8/8 OK`
- `round4/{proj13,lib8to11,rigidity4}/SHA256SUMS`: `111/111 OK`, `37/37 OK`, `13/13 OK`
- `round5/{proj13,lib8to11,rigidity4}/SHA256SUMS`: `49/49 OK`, `46/46 OK`, `16/16 OK`
- `RESULTS.md` (`22,764 B`, Dec 7 18:46, sha256 `12492f8afb3c8e42b66e189a1f5689fa38783c7bafdc41ff5bff61aaa5d66128`): untouched since Round 4 closure.
- `HANDOFF.md` (`27,349 B`, Dec 7 14:45, sha256 `bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7`): untouched.
- `../private-bench/`: never read or touched. No packages installed; no git commits or pushes made.

---

## 4. Remaining Open Items (Global PC-1816 Status)

1. **Global sub-45 shapes (`5×8`, `6×7`, `6×6`, `5×7`, `4×10`, `4×11`):** Remain globally **OPEN**; record remains Cabello `5 × 9 = 45` (`literature`).
2. **Projective `5×8` / `6×7` at `|Φ₃⟩` (`proj13`):** Gap between exact ray lower bounds (`R ≥ 17` unconditional; `R ≥ 20` if `|A ∩ B| = 0`, `R ≥ 18` if `|A ∩ B| = 1`) and `R = 33` (Cabello) remains open; exhaustive SAT `UNSAT` not reached within wall-time budgets. Exact values of `R_min(11) ∈ {18,19}`, `R_min(12) ∈ {18..20}`, `R_min(13) ∈ {20..22}` remain open.
3. **Fixed-library all-state coverage (`lib8to11`):** `81.21%` of `E57` unrelated `m = 8..11` configs (mostly `m = 9..11`) and `u12`/`gauss2`/`real2` complements remain certified only numerically (at `G = I/3` or sampled `G`).
4. **Four-setting rigidity (`rigidity4`):** Exact `ℂ³` proof of 4-outcome `f_{C2} ≤ 1` (`Thm C2`) remains open (`numerical` max `≤ 1 + 1.63e-8`); global uniqueness of Hesse across unrestricted 16D `SU(3)³` (and `W = ∅` across full 9D `SO(3)³`, including true Cabello `O_Cabello` with `∑ O_{ij}⁴ = 11/9` + general `O, O'`), as well as unrestricted non-projective `4×B` POVMs outside `δ₀ = 0.00066`, remain open.

---

## 5. Independent Audit Replay Commands

```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8
python3 -B round5/verify/audit_proj13.py
python3 -B round5/verify/audit_lib8to11.py
python3 -B round5/verify/audit_rigidity4.py
```
