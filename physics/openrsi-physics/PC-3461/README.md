# PC-3461 · Five-dimensional vacuum near-horizon geometries

**Lean verifies a regular, non-affine solution at Λ = −1 on [−1, 1].** Its warp factor satisfies Γ‴(0) = Γ(0)/10000 > 0. Every affine function has zero third derivative, so this example disproves the universal affineness claim in the [formal milestone](FORMAL_SCOPE.md).

[Read the negative-Λ assessment (Word)](output/PC-3461-assessment.docx) or [view the report on GitHub](NEGATIVE_PROGRESS.md). It covers the geometric classification, exact counts for branches approaching Kerr and the open question of detached components.

## Read the proofs

- [Classification for positive Λ](POSITIVE.md) proves the Kerr–de Sitter result, including single rotation, rotating Nariai horizons and the triple root. See [the lens-space identifications](POSITIVE_ISOMETRIES.md), [Lean classification theorem](lean/PositiveClassification.lean) and [verification transcript](lean/results/positive.txt).
- [Global geometry for negative Λ in Lean](GLOBAL_VERIFICATION.md) proves [bijections on isometry classes](lean/CatalogResolution.lean) starting with a smooth horizon metric and one-form. It also constructs [genuinely non-Kerr solutions on every lens space](lean/CatalogFamily.lean).
- [Classification for negative Λ](NEGATIVE.md) gives a three-parameter description with [one analytic matching equation per chart](MATCHING.md). The [Lean proof](lean/NegativeClassification.lean) establishes the orbit equivalence, uniqueness, axis reversal and a criterion separating affine and non-affine solutions. See the [replay transcript](lean/results/negative.txt) and [symbolic checks](lean/results/negative-symbolic.txt).
- [Analytic endpoints and local spacetime isometries](ADS_VERIFICATION.md) gives the [Lean shooting theorems](lean/AdSResolution.lean), [regular-chart isometry proof](lean/AdSLocal.lean) and [kernel replay](lean/results/ads.txt).
- [Negative-Λ branch topology](BRANCH_TOPOLOGY.md) gives the sharp large-order threshold, finite fibers and the structure of the fixed-\(K\) graph. Its unique noncompact component contains Kerr, has one end and has infinitely many independent cycles.
- [Lens-space quotients and isometries](LENS_SPACES.md) gives the label rules for both signs of Λ. See the [Lean proof for period lattices](lean/LensClassification.lean), [formal replay](lean/results/lens.txt) and [independent tests](lean/results/lens-symbolic.txt).
- [Why the geometry is genuinely non-Kerr](NON_KERR.md) rules out a local isometry even when it moves the horizon. The [additional Lean proofs](lean/NonKerr.lean) check the scalar obstruction and the key pointwise algebra.
- [Existence argument](EXISTENCE.md) follows the contraction estimates used in Lean.
- [Lean proof and reproduction instructions](lean/README.md) explain the construction, the [final theorems](lean/Existence.lean.inc), and how to rerun the [compiler checks](lean/results/existence.txt) and [Lean and Nanoda replay](lean/results/export.txt). Rebuilding requires authorized access to the original challenge.
- [Five-page proof](output/pdf/PC-3461-counterexample.pdf) and [TeX source](output/pdf/PC-3461-counterexample.tex) give a separate derivation with a sharper estimate.

The [original physics question](sources/PC-003461.json) also asks for a classification up to isometry. The [broader analysis](SOLUTION.md) explains the results and scope. For negative Λ, the geometric classification uses the triples solving a smooth two-axis problem. Determining the topology of that parameter set at all oscillation orders is a further question. The positive-Λ global isometry arguments use written proofs. No official benchmark verdict is claimed.

The [original research snapshot](RESEARCH_SNAPSHOT.md) preserves the starting conjecture, bibliography and instructions for [replaying the symbolic checks](RESEARCH_SNAPSHOT.md#reproduce-the-symbolic-checks).
