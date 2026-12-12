# PC-1816 · Round 5 Index & Verified Summary (7 December 2026)

Round 5 executed three parallel research tracks plus an independent skeptic audit. **The global minimum question product for PC-1816 remains OPEN** (best known record: Cabello's `5 × 9 = 45`, `literature`; real `5 × 11 = 55` in [`../followup/`](../followup/); no game with product `≤ 44` was found).

Labels follow [`../RESULTS.md`](../RESULTS.md): **`exact`** (proof or exact-arithmetic certificate verified in stock `python3` 3.9 stdlib with assertions enabled, no `-O`), **`numerical`** (floating-point LP/SDP/SOCP/optimization), **`negative search`** (nothing found in a stated bounded family), **`literature`** (external published/preprint result or earlier round).

---

## Directory Index

| Directory / File | Role | Status | Checksums | Primary Report |
|---|---|---|---:|---|
| [`lib8to11/`](lib8to11/) | Track 1: Massive `E57` + hybrid `E57+Titov` all-state exact bundles (`m = 7..11`), `G ≠ I/3` scan | **PASS** | `46/46` | [`lib8to11/REPORT.md`](lib8to11/REPORT.md) |
| [`proj13/`](proj13/) | Track 2: Ray-indexed LRAT proofs (`ks_uncond`, `onb_pack`), 3 new cores, CEGAR & alg sweeps | **PASS** | `49/49` | [`proj13/REPORT.md`](proj13/REPORT.md) |
| [`rigidity4/`](rigidity4/) | Track 3: Universal 4-state bounds, shared-ray proofs, wider/POVM local & 3D/4D global rigidity | **PASS** | `16/16` | [`rigidity4/REPORT.md`](rigidity4/REPORT.md) |
| [`verify/`](verify/) | Zero-shared-import skeptic audit scripts (`audit_*.py`) & consolidated audit report | **PASS** | — | [`verify/AUDIT.md`](verify/AUDIT.md) |
| [`verify_all.sh`](verify_all.sh) | Unified top-level replay (181 prior protected sums + all 3 tracks + all 3 independent audits) | **PASS** | `292/292` total | — |

---

## Verified Highlights by Track

### 1. All-State `E57` & Hybrid `E57 + Titov` Certification (`lib8to11/`, [`REPORT.md`](lib8to11/REPORT.md))
- **9 unified `ℤ[√-3]` exact all-state certificate bundles (`exact`, all pure/mixed states incl. rank-deficient marginals, arbitrary finite complex opposing POVMs):**
  - Total `6,071,175 B` covering **`955` direct symmetry orbits** = **`250,816` direct configs** (`798 empty_W + 25 clique + 132 tree`, `66,231` tree nodes; `126` live orbits using `654` exact stabilizer Voronoi cuts across `G432` order `432` and `Stab(Titov-12)` order `108`).
  - **`hybrid_e57_titov_exact.json.gz` (`m = 9..11`, `K = 4`):** `132` direct orbits (`6,478` direct configs: `110 empty_W + 12 clique + 10 tree`, `8,046` tree nodes; all `21` Titov rays embed inside `E57`).
  - **Flagship `E57 m = 8` orbit `[11, 12, 14, 15, 16, 17, 19, 20]` (`orbit_size = 3`):** exact all-state `min ≥ 6` zero-branching `6`-clique (`13` word cuts + `20` exact Voronoi cuts).
  - **Exact downward monotonicity (`E57`, excluding `cab9`):** `m = 7` bonus `132,669` (`77.79%`); `m = 8`: `640` orbs / `189,804` (`59.36%`); `m = 9`: `486` / `155,955` (`31.35%`); `m = 10`: `190` / `57,612` (`8.91%`); `m = 11`: `24` / `4,140` (`0.59%`). Totals: **`m = 8..11`: `1,340` orbs / `407,511` R5-only (`18.79%`), `407,711` R3+R5**; **`m = 7..11`: `540,180` R5-only / `540,380` R3+R5**.
  - Double-verified in `ℤ[√-3]` Sylvester (`verify_e57_allstate_zsqrt3.py`, `34/34` neg ctrls) and zero-shared-import `ℤ[ω]`/`ℚ(ω)` Hermitian `LDLᵀ` (`independent_verify_zw.py`), plus 3rd PD method (`6×6` real symmetric integer Bareiss on all `17,794` Hermitian `M` matrices + `17/17` extra hostile controls on both verifiers) in [`verify/audit_lib8to11.py`](verify/audit_lib8to11.py).
  - *Minor notes:* Exact `round3/` corollary overlap is `594/702` (`m = 10`) and `2,925/2,925` (`m = 9`) already inside Round 5's unrelated certs, contributing **`+108` net new at `m = 10`** and **`+0` at `m = 9`** (`92 + 108 = +200` total above R5-only). `reconcile_results.py` does not itself assert `K = 5` (`m=8`) / `4` (`m=9..11`, hybrid); verified directly on all 9 pinned bundles by `audit_lib8to11.py`.
- **Non-maximal probes & rigorous CG screening (`numerical` / `negative search`):**
  - `run_cg_rigorous` fixes Round 4's `mu_cut` ordering (`e57_exact_core.py:1091-1092`). `864/864` non-maximal probes (`comp=True` vs `comp=False` separated; outer-relaxation catch `[1,3,4,7,10,11,13,16,17]`), `52` extra configs, `tail_resolutions.json` (`4` `m=10` + `3` `m=9` exact `empty_W`), and hybrid screens (`0` games beating `5×9`).

### 2. Ray-Indexed LRAT Lower Bounds, New Cores & CEGAR (`proj13/`, [`REPORT.md`](proj13/REPORT.md))
- **Unconditional `ℂ³` KS / projective PT ray bound at `|Φ₃⟩` (`exact`):**
  - **`R ≥ 17` distinct rays** for *any* projective-both-sides two-qutrit PT game of *any* shape `m × n` (no distinct-basis assumption; repeated bases and `A_x = B_y` allowed): exact peeling induction + `14` pure-RUP LRAT proofs `ks_uncond_R03..R16.json.gz` (`806,872` steps, `3,451` kept exact lemmas, `127,803,216 B`). *(Literature context: published `ℝ³` SAT+CAS KS bounds reach `R ≥ 24`.)*
- **Exact minimum rays `R_min(k)` for `k` pairwise distinct ONBs in `ℂ³` (`exact`):**
  - `12` pure-RUP LRAT proofs `onb_k07_R12..onb_k13_R19.json.gz` (`245,986` steps, `308` kept exact lemmas, `77,786,854 B`) + `7` exact `ℤ³` witnesses (`results/exact_onb_witnesses_Z3.json`): **two-sided exact `R_min(7) = 13`, `R_min(8) = 15`, `R_min(9) = 16`, `R_min(10) = 17`** (identically over `ℝ³` and `ℂ³`), plus **`18 ≤ R_min(11) ≤ 19`**, **`18 ≤ R_min(12) ≤ 20`**, **`20 ≤ R_min(13) ≤ 22`**.
  - Corollaries for distinct-per-party `5×8` and `6×7`: **`R ≥ 20`** when `|A ∩ B| = 0` (`k = 13`), **`R ≥ 18`** when `|A ∩ B| = 1` (`k = 12`).
- **3 new pure-orthogonality `ℂ³` core certs (`exact`):** Non-isomorphic to each other and all `65` Round 4 cores, `0` non-injective homomorphisms into `E57` or `Peres-33`, `100%` edge-drop rejection: `r5_onb_pack_mlp_15v_27e.json` (`rhs = -5000`), `r5_onb_pack_mlp_16v_28e.json` (`rhs = -5000`), `r5_onb_pack_regamma_sdp_17v_33e.json` (`spd = 1`, `rhs = -1,498,471`). Replayed by `verify_round5.py` (`59/59` neg ctrls) and independently via zero-shared-import flat-array LRAT replay (`1,052,858` steps / `3,759` lemmas / `205,590,070 B` + `24/24` hostile ctrls) in [`verify/audit_proj13.py`](verify/audit_proj13.py).
  - *Minor notes:* (i) `R` in `ks_uncond` counts distinct rays in the **steered / conjugated-Bob union `|A ∪ B*|`**, since `p(a,b) = (1/3)|⟨a|b*⟩|² = 0 ⇔ a ⊥ b*`. (ii) `ks_uncond` uses the **complete-triple KS convention** inside `S` (exact for projective-both-sides PT games). (iii) `verify_round5.py:446` silently treats explicit `Z_M: None` as `Z_M = 0` (sound; all 7 `get_opt_list` fields raise `CertError`). (iv) `r5_onb_pack_regamma_sdp_17v_33e.json` is already linearly refuted by `alpha + beta` alone (`rhs = -185,434 < 0` with `Z_M = 0`).
- **Budgeted CEGAR & high-`R` algebraic sweeps (`negative search`):**
  - `228/228` sampled slot-CNF SAT models (`70` `5×8`, `158` `6×7`) refuted strictly by exact filters (`lm_tested = 0`, all `TIME_LIMIT`; both shapes remain **OPEN**). Algebraic/Fourier sweeps (`7,110` alg lib, `2,160` Fourier, `468` `Cabello5+1`, `750` `H₃`, exhaustive Peres-33 `4,368` `m=5` & `8,008` `m=6`, `900` Peres-57): `0` games beat `5×9`.

### 3. Four-Setting Universal, Local & Global Rigidity (`rigidity4/`, [`REPORT.md`](rigidity4/REPORT.md))
- **Exact all-state, all-POVM theorems (`exact`, 4 standalone verifiers, `40/40` built-in + `11/11` extra CLI hostile controls, all pure/mixed states incl. rank-deficient marginals):**
  - **Universal 4-state inequalities & state bounds** (`verify_universal_4state.py` + `cert_ppt18_cuts.json`): **Thm U1a** (4-line SOS in all `ℂ^d`: `a+b ≤ 1`, `a+b+c ≤ 4/3`, `5∑a²+3∑ab ≤ 5`, `λ₁ < 0.644225`); **Thm U1b** (`7` exact 3-way PPT cuts = `105` Bareiss SPD integer blocks: `α = 17/25 ⇒ 75(Tr G²)² + 51 Tr(G⁴) ≤ 25`, **`λ₁(G) < 0.635337`**, **`λ₃(G) > 0.001247`** excluding all `rank(G) ≤ 2` via `201/200 > 1`; `α = 11/16 ⇒ λ₁ < 0.634640`; `α = 1 ⇒ f_{C2} ≤ 693166759/584672400 ≈ 1.185564`); **Thm U2** (4-Heron-triangle reduction to rank-1 `(1,1,1,1)` on `rank(G) = 3, u_i > 0`); **Thms S1, S2, S3** (shared-ray exclusions: `28/9 > 3`, `λ₃ < 0.261204` / `11/9 > 1`, `17/9 > 16/9`).
  - **Wider projective & non-projective Hesse local rigidity** (`verify_hesse_povm_local.py`, `ℚ(√3)[i]`): **Thm A-R5** (Procrustes 24D, `C_err = 0`, `ρ_A = 23/500`, **unaligned projector radius `d₀ = 187/10000 = 0.0187`**, `18.7×` Round 4); **Thm B-R5** (6D `{M₀, M₁, M₂, B₃}`, **`ρ_{B3} = 8/125 = 0.0640`**); **Thm P-R5** (all finite outcome counts, all effect ranks `1,2,3`, **`w_min = 0`**: cluster radius **`δ₀ = 33/50000 = 0.00066`**, `C_quad · q_ap = 0.9818 < 1`; Corollary P-split `c_lin = 0.023955` at `‖H₀‖_F = 2`, equivalently `c_lin / 2 = 0.011977` as the exact leading linear slope at `‖H‖_F = 1`, where `‖H_g(U)‖_F = 2 + O(s̃)` adjusts only `O(s̃²)`).
  - **Four global real 3D/4D families** (`verify_real4d_global.py` + `cert_real4d_global.json.gz`, pure `ℤ`/`Fraction`): `W = ∅` globally (`14,518` D-leaves / `14,119` unique certs) for `R3_cab` (3D **`{I, O_trig, O, D₁ O}`** — `O_trig` is the Helmert/trigonal basis with normalized cols `(1,1,1)/√3, (1,-1,0)/√2, (1,1,-2)/√6`, `∑ O_{ij}⁴ = 4/3 ≠ 11/9` of Cabello's matrix; JSON key `"R3_cab"` retained for cert compatibility), `R4_d1`, `R4_cyc`, and `R4_zy_diag`.
  - **Two global complex non-Hadamard families completing any qutrit MUB triple** (`verify_complex4d_global.py` + `cert_complex4d_global.json.gz`): 5-line Lemma MUB3 + `C3_OM3` (unique viable `O M₃ ~ M₃` at `G = I/3`, `874` H-leaves into Thm B-R5 + `20,346` D-leaves) + `C4_dsym_SO3` (`W = ∅`, `6` X + `900` D-leaves).
- **Numerical & 100%-logged POVM searches (`numerical` / `negative search`):**
  - 4-outcome `ℂ³` `f_{C2} ≤ 1` & `simple`/`pure28`/`exact31` remain **OPEN** for exact proof (`numerical` audit in `results/c2_4outcome_audit.json`: `900` Heron BFGS + `800` Stinespring BFGS + `60` 16×16 real PPT aggregate + `15` 32×32 complex PPT).
  - Logged Stinespring search (`results/povm_search_r5.json`: `17` families, `136` restarts, `124/136` strict-valid, FD grad `rel_err = 5.50e-5`, Hesse control `2.70e-11`, `8`-pt cusp curve, tetrahedron & rank-2 controls) and joint `4×10`/`4×11` search (`results/joint_4x10_11.json`: `5` configs, `0` viable, `best_strict τ_F ≥ 0.032897`).
- **Audit fixes verified (see [`verify/AUDIT.md`](verify/AUDIT.md) §2.3):** Renamed `R3_cab` prose/docstrings from `O_Cabello` to Helmert/trigonal `O_trig` with explicit `Fraction(4,3) != Fraction(11,9)` assertion (JSON key kept; zero cert rebuild), removed unserialized single `u` vector citation from `REPORT.md:98`, and added `m_neg_ub <= mu_blk_ub` + `den = 10⁹` `cph2` `2|α|(1 - cos φ)` `require(...)` guards in `verify_hesse_povm_local.py`.

---

## Exact Replay Command

Requires only stock system `python3` (`3.9+`, standard library only, run **without** `-O`; zero third-party imports):

```bash
bash round5/verify_all.sh
```

This verifies all `181` prior protected checksums (`followup/` 12, `round3/` 8, `round4/*/` 161), all `111` Round 5 track checksums (`proj13/` 49, `lib8to11/` 46, `rigidity4/` 16; **`292/292` total**), all three Round 5 exact verifier suites (`133/133` built-in negative controls + all `-O` guards), and all three zero-shared-import independent skeptic audit scripts (`round5/verify/audit_{proj13,lib8to11,rigidity4}.py`, `52/52` extra hostile controls).
