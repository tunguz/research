# PC-3461 · Five-dimensional vacuum near-horizon geometries

**Lean verifies a regular, non-affine solution at Λ = −1 on [−1, 1].** Its warp factor satisfies Γ‴(0) = Γ(0)/10000 > 0. Every affine function has zero third derivative, so this example disproves the universal affineness claim in the [formal milestone](FORMAL_SCOPE.md).

## Read the proof

- [Existence argument](EXISTENCE.md) follows the contraction estimates used in Lean.
- [Lean proof and reproduction instructions](lean/README.md) explain the construction, the [final theorems](lean/Existence.lean.inc), and how to rerun the [compiler checks](lean/results/existence.txt) and [Lean and Nanoda replay](lean/results/export.txt). Rebuilding requires authorized access to the original challenge.
- [Five-page proof](output/pdf/PC-3461-counterexample.pdf) and [TeX source](output/pdf/PC-3461-counterexample.tex) give a separate derivation with a sharper estimate.

The [original physics question](sources/PC-003461.json) also asks for a classification up to isometry. The [broader analysis](SOLUTION.md) discusses that question and the remaining open cases. The formal proof covers the counterexample. No official benchmark verdict is claimed.

The [original research snapshot](RESEARCH_SNAPSHOT.md) preserves the starting conjecture, bibliography and instructions for [replaying the symbolic checks](RESEARCH_SNAPSHOT.md#reproduce-the-symbolic-checks).
