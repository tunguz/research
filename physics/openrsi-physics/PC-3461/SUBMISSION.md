# PC-3461 · Frozen deliverables and submission guide (18 December 2026)

This note freezes the settled, verified results of PC-3461 on `main` (reconciling pull requests #8 and #9) and collects the ready-to-submit materials for the Physics Commons Lean benchmark target and the accompanying manuscripts. The remaining open problem — uniform-in-order non-detachment at negative Λ for orders 4 ≤ n < N — is documented separately in [the 18 December handover note](review/new-lines-2026-12-17/README.md) and does not block sharing or submitting the results below.

## 1. Settled results ready to ship

| Deliverable | Statement | Verification status | Primary files |
|---|---|---|---|
| **Positive-Λ classification** | Every nonstatic 5D vacuum near-horizon geometry with Λ > 0, S³ universal cover and U(1)² symmetry has affine warp (Kerr–de Sitter and compatible lens quotients). | **LEAN + NANODA** (intrinsic reduction, lens model, local isometries); written global spacetime extension. | [POSITIVE.md](POSITIVE.md), [lean/POSITIVE_GLOBAL.md](lean/POSITIVE_GLOBAL.md), [lean/results/positive-global.txt](lean/results/positive-global.txt) |
| **Negative-Λ refutation of universal affineness** | For every Λ < 0 there exist regular non-affine solutions on S³ and compatible lens spaces; in normalized units Λ = −1, an explicit solution satisfies Γ‴(0) = Γ(0)/10000 > 0 and disproves the V1 Lean target (`PC3461.not_affine_target`). | **LEAN + NANODA** (standard axioms only; 35 axiom reports in `verify.py`). | [EXISTENCE.md](EXISTENCE.md), [FORMAL_SCOPE.md](FORMAL_SCOPE.md), [lean/Existence.lean.inc](lean/Existence.lean.inc), [lean/results/export.txt](lean/results/export.txt) |
| **Corrected two-sign Lean target** | `PC3461.affineness_iff_positive`: for Λ ≠ 0, universal affineness of regular spherical vacuum data holds if and only if 0 < Λ. | **LEAN + NANODA** (71 axiom reports, standard axioms only). | [lean/SignCriterion.lean](lean/SignCriterion.lean), [lean/results/sign-criterion.txt](lean/results/sign-criterion.txt) |
| **Negative-Λ global structure & connectivity (orders 0–3, and n ≥ N)** | Implicit 3-parameter classification; countably many bifurcation branches from Kerr–AdS₅; no detached family at orders 0–3 (computer-assisted, replayed in full on 16 December) and no detached family for all sufficiently high orders n ≥ N (qualitative). | **LEAN** (global geometry/isometry classes, order-0 variation bounds) + **CERTIFIED** (orders 0–3) + **WRITTEN ARGUMENT** (n ≥ N). | [SOLUTION.md](SOLUTION.md), [ORDER_ZERO_CONNECTIVITY.md](ORDER_ZERO_CONNECTIVITY.md), [FULL_PROJECTION.md](FULL_PROJECTION.md), [review/independent-2026-12-16-connectivity/README.md](review/independent-2026-12-16-connectivity/README.md) |
| **Extremal Kerr–AdS₅ biaxial growing mode** | Linear vacuum metric perturbation of extremal equal-spin Kerr–AdS₅ at r₊² = 7/5 with growth rate σ ∈ (0.00282020163615369383, 0.00282020163615369385), fixed conformal boundary metric, smooth axes and future horizon, and non-pure-gauge proof. | **LEAN + NANODA** (`kerr_mode_instability`, `chart_einstein_iff`). | [output/pdf/PC-3461-Kerr-instability.pdf](output/pdf/PC-3461-Kerr-instability.pdf), [lean/EVANS.md](lean/EVANS.md), [lean/results/evans.txt](lean/results/evans.txt) |

**Explicitly open (not claimed here):** whether any detached non-Kerr family exists at Λ < 0 for intermediate oscillation orders 4 ≤ n < N (no numerical candidate was found across 61 levels K ∈ [10⁻⁵, 0.04378] and down to K = 10⁻¹²; see [review/new-lines-2026-12-17/README.md](review/new-lines-2026-12-17/README.md)).

## 2. Benchmark target submission brief (OpenPhysics-Bench `PC-003461`)

Use the summary below when opening an issue or pull request against `OpenPhysics-Bench/physics-commons-tasks` (task `tasks/PC-003461`) to report the false V1 target and propose the corrected replacement. No gated challenge files are copied or needed here; all local verification logs use only the public predicates.

> **Title:** `PC-003461`: V1 Lean target is false for Λ < 0 (Lean/Nanoda counterexample + proved two-sign replacement)
>
> **Summary.** The registered V1 Lean target `biaxial_horizon_gamma_affine_of_regular_spherical_data` asserts that for every `Λ ≠ 0`, every smooth regular spherical solution of the biaxial 5D vacuum near-horizon equations has affine warp factor `gamma` on `[a, b]`.
>
> - **Positive Λ (`0 < Λ`):** True. Integration by parts of `(Q³ Γ''' / Γ)' = 10 Λ Q² Γ''` forces `Γ'' = 0`. Formalized in Lean as `PC3461.PositiveReduction.positive_affine` (`lean/PositiveReduction.lean`), together with the global Kerr–de Sitter classification (`lean/POSITIVE_GLOBAL.md`).
> - **Negative Λ (`Λ < 0`):** False. There exists an explicit smooth regular vacuum solution on `[-1, 1]` at `Λ = -1` with `Γ'''(0) = Γ(0) / 10000 > 0`, contradicting affineness. Formalized in Lean 4.35.0 as `PC3461.non_affine_exists` and `PC3461.not_affine_target : ¬ AffineTarget` (`lean/Existence.lean.inc`), checked by `leanchecker` and `nanoda_bin` with standard axioms `[propext, Classical.choice, Quot.sound]` (`lean/results/export.txt`, source SHA-256 `8888f0363b2c052aef6852a8b7af39068193beef3d678d54d25ef4137f981c6e`).
>
> **Proposed V2 replacement target (`lean/SignCriterion.lean`).** Keeping the exact existing challenge predicates (`OrbitData`, `RegularSphericalData`, `VacuumEquations`), place the universal quantifier over solutions inside the equivalence:
>
> ```lean
> theorem affineness_iff_positive (Λ : ℝ) (hΛ : Λ ≠ 0) :
>     (∀ (a b : ℝ) (d : OrbitData), RegularSphericalData a b d →
>       VacuumEquations Λ a b d →
>       ∃ m s : ℝ, EqOn d.gamma (fun x => m + s*x) (Icc a b)) ↔ 0 < Λ
> ```
>
> This statement is already proved in `lean/SignCriterion.lean` (SHA-256 `ac8dbbf50f8a22872aa511b8d89e2dfd40fc1a5575d2393f3e21aca9ba0a1d1a`) and verified by Lean 4.35.0, `leanchecker`, and `nanoda_bin` with standard axioms only (`lean/results/sign-criterion.txt`, 71 axiom reports).
>
> **Local replay (with the authorized task installed):**
> - Counterexample & V1 type match: `python3 -B lean/verify.py`
> - Corrected two-sign criterion: `python3 -B lean/verify_negative.py --sign`
> - Positive-Λ global classification: `python3 -B lean/verify_positive_global.py`

## 3. Manuscripts and review packet ready for sharing

All archives and checksums were re-verified on 18 December 2026 (`SHA256SUMS`: 11/11 pass; `output/PC-3461-review.zip`: 56/56 internal SHA-256 pass; zero gated challenge material or canary GUIDs).

1. **Main horizon paper (15 pages):** [output/pdf/PC-3461-biaxial-horizons.pdf](output/pdf/PC-3461-biaxial-horizons.pdf) ([TeX source](output/pdf/PC-3461-biaxial-horizons.tex)) — rigidity for Λ > 0, non-Kerr bifurcation families and curvature obstruction for Λ < 0, implicit classification, and matched-spin area comparison near the first seed.
   - **Self-contained referee packet:** [output/PC-3461-review.zip](output/PC-3461-review.zip) (57 members, built by [research/package_review.py](research/package_review.py)).
2. **Companion Kerr–AdS₅ instability paper (5 pages):** [output/pdf/PC-3461-Kerr-instability.pdf](output/pdf/PC-3461-Kerr-instability.pdf) ([TeX source](output/pdf/PC-3461-Kerr-instability.tex)) — verified biaxial growing mode at r₊² = 7/5 with Lean proof (`python3 -B lean/verify_evans.py`).
3. **Standalone counterexample note (5 pages):** [output/pdf/PC-3461-counterexample.pdf](output/pdf/PC-3461-counterexample.pdf) ([TeX source](output/pdf/PC-3461-counterexample.tex)) — shortest direct contraction proof of the negative-Λ counterexample.
4. **Before external posting (arXiv / journal):** both `.tex` drafts currently carry `ANONYMOUS RESEARCH DRAFT` / `ANONYMOUS LOCAL DRAFT` headers for blind review; add author block and update the date line before public preprint upload if posting non-anonymously.
