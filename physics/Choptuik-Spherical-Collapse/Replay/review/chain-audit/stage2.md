# Stage 2 audit

**Conditional pass for the reduced theorem.** I found no broken implication in the trial, exterior count, growing line, or transfer of that line to the physical section. The new proof starts and ends at the actual turn. It reaches the proposition in `paper/four_stage_audit/local.tex:193–204` directly. This route leaves the older intermediate calculations at the binary cut and their arc transfers unaudited.

## Reproducible check

From the repo root run

~~~sh
.venv/bin/python -B -S review/chain-audit/contour.py
~~~

The check uses standard-library rational arithmetic on the component witnesses. It re-sums the trial residual from the four unscaled terminal errors, checks the common anchor and RT table, and takes the hull of the overlapping Stage 1 and trial intervals for \(T,\nu\). It bounds square roots by integer square roots with outward rounding, \(2\pi\) by alternating Machin series, positive exponentials by Taylor sums plus a geometric remainder, and negative exponentials by reciprocals of lower sums. It recomputes the inner-circle estimate and all six forward entries using the source bounds as first recorded in temporal.json and high.json. Reusing the rounded summary fields can lose the last digits of the forward ceilings.

The resulting residual is below \(6.104\cdot10^{-16}\). The inner and forward feedback factors are below .450032 and .112284. The circle resolvent is below 150,600,000. With the printed forward rows the positive two-by-two majorant sends \((55,1)\) strictly below \(41.25(55,1)\). Its resolvent at 100 gives the fixed-point and tilt bounds in spectral-independent/continuum.md, lines 209–269. I checked both tilts, first for the normalized trial and then for the corrected vector. The correction costs less than \(1.85\cdot10^{-17}\) in \(H\). Triangularization in the corrected splitting proves simplicity. The left norm is below 60.40 and the complementary powers are bounded by \(3378(41.25)^j\). This last estimate is a relative gap in \(H\). Absolute decay on the stable part requires the separate .9 contour and removal of the two gauges.

Using \(6\log 2+\log(\mu/64)\) and positive atanh series with an explicit tail gives

\[
 .3739607160125740487872 \le T/\log\mu
 \le .3739607160125741085406 .
\]

This fits the paper's interval (paper.tex, lines 151–154). The inner power prefactor is below 136,000,000 and the full forward norm below 2010, as used in escape-independent/window/close_window.py, lines 103–118.

## Second root count

Write the model in spectral-independent/finite.json as \(u^{74}p(u)/1024\), with \(p\) of degree seven and leading coefficient 1024. Exact substitution gives opposite signs at the ends of each interval

\[
 (-1/4,-1/5),\quad (-1/16,-1/20),\quad (10/9,2),\quad (3,4),\quad (111,112).
\]

In \(p(-1/80+w/64)\) the quadratic coefficient has modulus above .95 and all the others sum in modulus to less than .649. Rouché gives two roots in this disk, disjoint from the five intervals. These account for all seven with multiplicities. On \(|u|=1\) the product of the distance bounds gives a model modulus of at least

\[
 (3/4)(15/16)(311/320)^2(1/9)(2)(110)>16.23 .
\]

The determinant coefficient error is below .001347 by spectral-independent/finite.py, lines 140–174. A second use of Rouché gives 78 roots inside and three outside, without the Schur recursion or grid positivity test for the count. The transfer still needs the coefficient error bound. Twisted gains still need the trigonometric interpolation proof for the whole circle. The displayed ceiling for \(q\) alone cannot validate an inverse at a nearby \(q\). The finite computation uses the actual ball before reporting the ceiling (finite.py, lines 184–211).

## Analytical interfaces checked

Paths in this section are relative to review/.

* **RT and sign.** The clock uses the unreflected cone while the optical pullback uses the reflected argument (rt-independent/geometry/README.md, lines 322–331). The axis trace has the opposite sign from the physical wave. Its falling zero therefore gives the rising wave turn at \(\phi=u_*+\log(2)/\nu\) (trial-independent/phase.py, lines 120–176). The endpoint weight uses the physical half-period \(T\) over optical length \(L=2\pi\). In the fixed physical linearization the velocity variation contributes \(+w_y\,\delta b\). Transport of \(J^2\) cancels the \(b_y\) reaction and the signed return is \(-e^{T-2\nu L+\lambda L} E_\lambda(L,0)\) (retention-independent/graph.md, lines 142–174).
* **Trial and normalization.** The stencil on the five raw packets only defines a proposed tangent. The differentiated equation, seams and launch data must control its actual error. I checked the dual norm weight \(2^{-14}\), the unscaling, the interior terminal time and both coordinate corrections \(\delta s=-I_e/E,\ \delta X=(I-XI_e)/E\). The coefficient of \(I_e\) in the negative residual is \(-J^2C/E\). The four gains include the derivative of the primitive. See trial-independent/transport.md, lines 49–88 and 187–199, chart.md, lines 166–234, chart.py, lines 402–480, and verify.py, lines 41–84. This argument uses smooth perturbation at the base and does not require same-level nonlinear differentiability.
* **Infinite modes.** Low input errors must include the high output force. The radial tail is charged separately from stored coordinates. The complex time strip is used for the finite reference, while the true correction is treated by a complex amplitude at real time (spectral-independent/spatial.py, lines 280–312 and 350–382, temporal.md, lines 5–23 and 81–148). In the high-input estimate both endpoint traces vanish by orthogonality to the constant and the linear anchored modes. The derivative excludes polynomial degrees through 79. The singular axis terms need the separate Hardy bound (high.py, lines 279–357).
* **Contour and regularity.** The Gram comparison must precede expansion of the signed mixed term, with the direct within-block term bounded separately (spectral-independent/finite.md, lines 16–74). The derivative exit trace for rough \(H\) data is an integrated trace obtained by translation and density. Orthogonality pays for \(\|PNh\|\) in the high energy inequality. The compact remainder and free norm below .9 then turn injectivity into invertibility along the homotopy (continuum.md, lines 45–115). The radial average identities gain one derivative, including at zero. Iterating the free inverse along generalized eigenvector chains preserves multiplicities at the stronger regularities (retention-independent/graph.md, lines 176–202).
* **Gauges and section.** The count uses no gauge labels. Ray variation and translation supply the two other exterior lines at \(\rho^{-1}\) and 1. Their jet determinant \(2a(0)f'(0)\ne0\) makes the section projection legitimate. The left functional kills both lines, so \(\Lambda\mathcal J Z=\Lambda D\) (retention-independent/graph.md, lines 204–261). No graph existence assumption enters the spectral count.

## Limits

The rational check consumes numerical witnesses. A fresh build of the trial, high, spatial, temporal, block and finite bounds remains essential. Running spectral-independent/close.py, lines 130–173, on saved summaries alone does not establish those bounds. See spectral-independent/rebuild.py, lines 24–85. Shared phase and chart code, RT hypotheses, the continuum arguments and upstream Arb/FLINT arithmetic remain dependencies. This audit supplies a second proof of the finite count and checks the scalar implications. It does not formally verify the hand arguments or independently replace all upstream arithmetic.
