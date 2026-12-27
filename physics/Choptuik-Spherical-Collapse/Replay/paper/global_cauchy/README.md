# Global Cauchy realization and regularity

[Read the 29-page supplement](../../output/pdf/global_cauchy/global-cauchy.pdf) · [LaTeX source](global-cauchy.tex) · [Map of 27 referee obligations](obligations.csv)

This companion to [Section 6 of the illustrated paper](../four_stage_review/global.tex) at `4018f4be1425d0a515e81c9872af8cadaa803331` addresses the [Cauchy referee's findings](../../review/four-stage-independent-2026-12-17/referees/cauchy-global/FINDINGS.md) and the remaining joins for all three signs of the parameter. The existing paper, review, certificates and release are unchanged.

## Main results

**Theorem 1.1** constructs smooth spacelike data and identifies both inclusions between their maximal globally hyperbolic future and the characteristic construction. The latter includes the added region before the original cone and the union of *all* smooth regular compact pasts from that cone. Each numerical comparison takes place inside this union. No claim is made that the comparisons cover the entire black-hole interior.

**Corollary 5.4** decouples the geometric construction from the sharp initial mass and edge calculations. For smooth compactly supported $h=(r\psi)_r$ analytic near the vertex, the matching radius and the earlier radiation can be chosen so the ADM mass exceeds the prescribed initial Bondi mass by less than any given positive tolerance, allowing equality. The uniform family version has common support and analyticity conditions. The scalar itself may have a nonzero $1/r$ tail.

**Corollary 1.2** applies the construction to the negative, critical and positive branches on the smaller outcome window. It uses the comparison results with the hypotheses specified in Section 6. In particular, the proof for the critical member exhausts all earlier regular cones. It makes no assertion about visibility of the singularity or extension across it. The positive mass is the limiting Bondi mass. The earlier flux contributes no additional term. **Corollary 6.3** gives the sharper positive mass bounds under the independent trapping inputs and the exterior proof.

## Where to review the proof

| Question | Location in the PDF | What to check |
| --- | --- | --- |
| Which part of H4 is imported? | [§1](global-cauchy.tex), pp. 1–3 | The smooth Einstein–scalar Cauchy theorem, including the universal embedding property. Equality of the two futures is proved later. |
| Which solutions count as regular? | [§2](regular.tex), pp. 3–8 | Both directions at the axis, smoothness across $r_v=0$, and enlargement of finite pasts. |
| How are the spacelike data obtained? | [§3](end.tex), pp. 9–15 | Smooth parameter dependence, all derivative orders after inversion at fixed areal radius, mass balance and the added null end. |
| Why is the constructed future contained in the maximal one? | [§4](development.tex), pp. 15–18 | Compact pasts, convergence of angular paths, and gluing to a Cauchy past by equality of all normal jets. |
| Could extra regular events be missing? | [§5](maximal.tex), pp. 18–22 | The two initial null feet on a signed radial plane give the whole characteristic past. See [Figure 1](feet-figure.tex) on p. 20. |
| Do all branch calculations live in that future? | [§6](branches.tex), pp. 22–28 | Fixed-label restarts, the full weak cut, critical curvature sequence, trapping annulus, exterior limit and conformal seam. |
| Which inputs are still conditional? | [§7](sources.tex), pp. 28–29 | Distinguish the Cauchy theorem, analytical arguments and numerical comparisons. |

The [obligation map](obligations.csv) uses the IDs in the [original referee ledger](../../review/four-stage-independent-2026-12-17/referees/cauchy-global/obligations.csv). Its entries point to arguments or assumptions. The map records no independent referee verdict.

## Reproduction

Run from the repository root. The first two checks need only Python's standard library. The third needs SymPy. The build used Python 3.12.16, SymPy 1.14.0 and Tectonic with the local bundle. Omit `--only-cached` for an initial TeX bundle installation.

```sh
s=paper/global_cauchy
python3 -B -S "$s/check_bounds.py"
python3 -B -S "$s/test_controls.py" -v
python3 -B "$s/check_identities.py"
mkdir -p tmp/pdfs/global_cauchy
tectonic -X compile --only-cached --keep-logs --keep-intermediates \
  -o tmp/pdfs/global_cauchy "$s/global-cauchy.tex"
```

- [Scalar checks](check_bounds.py) pin the two upstream reports and verify rational consequences of their endpoints and explicit reference bounds. These include the initial taper and mass, the quadrant contraction and lapse, the ADM excess, the critical clock and curvature, and the final rescaling of the improved positive coefficient.
- [Negative controls](test_controls.py) test the original data and nine in-memory mutations after the hash checks.
- [Symbolic checks](check_identities.py) verify 30 identities or tensor entries in the Bondi, interior double-null, earlier double-null and Gaussian normal calculations. They use formal derivatives subject to the stated equations.

These checks leave the underlying numerical enclosures and hand proofs subject to separate review. The branch arguments use the [transfer](../stage4_transfer/README.md), [mass](../stage4_mass/README.md) and [dispersion](../stage4_dispersion/README.md) supplements. The replacement calculations are the [independent negative sweeps](../../review/negative-independent/join.md) and [trapping addendum](../stage4_trapping/stage4-trapping.tex). The [Stage 3 supplement](../stage3_graph/README.md) specifies the projected direction and the local graph theorem. No numerical value of a nonlinear retention radius enters the global proof.
