# Independent audit of the RT background and optical phase

**Verdict.** The full numerical replay and additional checks below support
the [gauged existence and correction theorem](rt_proof.md) and its
transfer to the background return. I found no missing Stage 2 or Stage 3
premise in that argument. This conclusion is local to the chosen gauge,
parity class and joint ball. It gives no claim of global uniqueness.

**Low severity, historical proof only.** The reviewed version of
[the alternative block proof, §5](rt_contraction.md#5-alternative-using-the-original-rt-blocks)
charged \(\nu^{-140}\) for changing the norm of the inverse on the
\(250\times750\) block. Support alone warrants \(\nu^{-998}\) there,
since an input may have degree up to \(249+749\). The exponent 140
belongs to convolution by the \(41\times101\) coarse reference.
The [calculation](rt_contraction.py) already uses 998 in the alternative
argument and gives a sharp bound below .704894 with the historical
hypotheses. The active proof uses an independently verified inverse on
a different block and needs none of the missing historical vectors.

## Evidence

* I rebuilt [the RT proof](rt_proof.py) from both reference pairs.
  The parsed result matched every field of [the record](rt_proof.json).
  This included the 43-prime residual, 34,887 and 2,925 low columns
  with 93,297 and 17,355 output rows, 26,833,113 and 11,509,875 finite
  exterior columns and the infinite tail estimates. The defects are
  below .929698 and .874624. The gauge scalar replaces one primary
  column. Injectivity of the square finite block of \(V\) follows from
  invertibility of \(UV\), so the right inverse argument gives uniqueness.
* [Additional checks](audit_rt.py) differentiate the physical quadratic
  equations and surviving Bianchi terms. They recover the two bilinear
  norm tables and compare 281,588 coarse entries and 1,966,356 signed,
  weighted low profile entries, counting zeros. At both radial endpoints
  and four times \(k\pi\), exact dyadic values and derivatives give 32
  pointwise residual checks. The largest fraction of the respective
  norm ceiling is below \(3\,10^{-10}\). These samples help detect
  normalization and sign errors. Full support is covered by the rebuild.
* A direct coordinate calculation differentiates the four-dimensional
  metric through second order before specializing to the equator. It
  checks all sixteen Ricci equations and the wave equation against the
  RT rows, including the coupling \(2d\phi\otimes d\phi\). Spherical
  symmetry covers the other angles. Regularity at the axis still uses
  even analytic extension and \(A(\tau,0)=\mu\) in [the proof](rt_geometry.md).
* The optional handoff alone checks only the scalar intervals and
  provenance. I separately rebuilt all 1,024 pullbacks and 16,384 closed
  optical cells. The entire [phase record](phase_source.json) matched.
  A direct 512-bit evaluation of the axis polynomial including the RT
  correction puts the two signs at the printed optical bracket above
  \(2.41\,10^{-68}\) and below \(-1.04\,10^{-67}\), with strictly
  negative derivative on the larger isolation interval. The minus in
  the central scalar velocity makes this the rising turn. The cone
  clock exceeds .24709. This verifies the background windows. Moving
  the section for perturbed trajectories still requires the separate
  [transport and phase estimates](phase_source.md#3-moving-the-small-positive-return).

## Independent scalar check

Use \(b,e,f\) for the absolute scalar change, field change and residual
upper bounds in [the exact record](rt_residual.json). Directly take
\(L=\|H\|\|VH^{-1}\|/(1-\delta)<4956\), including the high identity.
For \(g=K_2+17K_1\), the correction map on the joint ball has majorant
\[
 L\{17f+[g(b+e)+102e]r+(g+51)r^2\}.
\]
Its derivative majorizes the Lipschitz constant by bilinearity.
The ratios to radius at \(r=2^{-277}\) and \(2^{-279}\) are below
.186 and .626, with Lipschitz constant below .039 on the larger ball.
Thus the same fixed point already lies strictly inside the smaller ball.

For the true sharp defect, the endpoint bound is below \(7/8\) and
the bound at \(u=128/129\) is below 13,000, using degree losses 102
for the sharp inverse proposal and 140 for the coarse convolution.
Hölder's inequality on each absolute weighted column bounds its sum at
\(\nu=u^\theta\) by \((7/8)^{1-\theta}13000^\theta\). For
\(16511/16512\le\nu<1\), AM–GM gives \(\theta\le1/128\).
The bound is below .944 since \(13000(7/8)^{127}<.944^{128}\).
This includes the selected interior scale, where differentiated
constraint residuals have finite norm. The correction retains its
endpoint weights.

## Reproduction and limits

Run from the repository root. The first command needs substantial RAM.

~~~sh
.venv/bin/python -B output/verification/reduced/rt_proof.py --rebuild --workers 12 --handoff
.venv/bin/python -B -c 'import json; from output.verification.reduced import phase_source as p; assert p.run(p.pull.build()) == json.loads(p.REPORT.read_bytes())'
.venv/bin/python -B output/verification/reduced/audit_rt.py
RT_RESIDUAL_LIVE=6 .venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_audit_rt.py tests/test_reduced_rt_*.py
~~~

The additional script pins the replayed records and shares the reference
reader and the definitions of the RT rows and Bianchi multipliers. It
does not reimplement the full integer matrix product or the modular
transform. Those still rely on the reviewed native integer bounds,
compiler, Arb and symbolic arithmetic documented in the component
proofs. The [negative tests](../../../tests/test_reduced_audit_rt.py)
change the scalar coupling, a coarse coefficient, a radial shift and
the sharp block support.
