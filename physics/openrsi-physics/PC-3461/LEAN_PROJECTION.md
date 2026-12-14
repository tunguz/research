# Lean proofs for signed connectivity, peak enclosures and long passages

**14 December 2026.** These 39 modules formalize parts of
[the projection argument](FULL_PROJECTION.md), the
[peak calculation](FINITE_PROGRESS.md) and the
[passage theorem](EFFECTIVE_BAND.md) in Lean 4.35.0 with
Mathlib. They are separate from the [existence proof](lean/README.md).
They have explicit hypotheses about real functions and sets.
The current development does not construct those sets from the
Einstein equations or verify the floating-point matrix tests. Two rational box
certificates for the order-one error estimates are verified
in the kernel in §7.

## 1. The signed limit at fixed angular level

Use \(A=U_A=\log(2m^3(1-m))\), \(a(U)=h_{\rm aff}(U)\) and let
\(C\) be the compactified limiting section in the \((U,h)\) plane.
Here \(m\) denotes the limiting homogeneous parameter.
[FullProjectionSection.lean](lean/FullProjectionSection.lean)
uses the following hypotheses.

* **Section** requires compact \(C\), analytic \(a\), no point of \(C\)
  at \(U=A\) except the pole, and a local equivalence near the pole
  \[
  (U,h)\in C \iff A-U=y^2\beta(y),\qquad y=a(U)-h,
  \qquad \beta(0)>0
  \]
  for analytic \(\beta\) at zero.
* **Simple** requires a local analytic defining equation \(\Phi=0\)
  at each point of \(C\) with \(U<A\) and finite nonzero
  \(c=y/(A-U)\). It requires
  \(\Phi_U+(a'(U)+c)\Phi_h\ne0\) at that point.
  There is no such test at the double end \(c=0\).

For the application, compactness comes from
[the endpoint analysis](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines).
The [coordinate calculation](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
uses the inverse of \(B(g)\) to give analytic \(a\) on the real line.
It gives a regular analytic graph
\(U=A-\beta_0(h-h_A)^2+O((h-h_A)^3)\), \(\beta_0>0\), at the pole.
Along this graph \(dy/dh=-1\) at the pole. Analytic inversion and
division by \(y^2\) give the stated germ with \(\beta(0)=\beta_0\).
These facts and the [exhaustion of the simple shots](FULL_PROJECTION.md#1-exhaustion-of-the-limiting-section)
are external inputs.

In Lean, **directional** checks the derivative in the coordinates
\((c,U)\mapsto(U,a(U)-c(A-U))\). **Section.proper** proves
compactness over a neighborhood of each nonzero direction.
**Section.reciprocal** proves that there is exactly one shot for
every sufficiently large \(|c|\). Compactness confines the possible
shots to the germ and \(1/c=y\beta(y)\) is locally invertible.

[FullProjection.lean](lean/FullProjection.lean) proves a general
continuation lemma **signedGraph**. It obtains local analytic graphs
by the inverse function theorem. Compactness rules out branches
entering from elsewhere, making the singleton-fiber condition open
and closed on the ray. The reciprocal result supplies one such fiber
on each ray. Thus **Section.bothGraphs** gives two connected analytic
graphs, and **Section.unique** gives, for every \(c\ne0\),
\[
              \exists!\ U<A,\quad (U,a(U)-c(A-U))\in C.
\]
No uniqueness of the shots is assumed in either section theorem.

## 2. Passing to finite order on a compact angular band

[FullProjectionBand.lean](lean/FullProjectionBand.lean) treats
the matching equation in [§3](FULL_PROJECTION.md#3-uniformity-in-angular-constant)
in variables \(x=(K,q)\), \(q=(\log g,\log P)\). Write
\[
 F_n(x)=\Phi(x)+e^{-(n+1)r(K)}a_n(x),\qquad
 D(f,x)=|f(x)|+\|\partial_q f(x)\|.
\]
Here \(a_n\) is the matching correction called \(c_n\) in that proof.

* **Band.tested_grad** transports a directional test through
  \((q_1,q_2)\mapsto(2q_1+q_2,-q_2/2)\) and a differentiable
  nonzero local multiplier. The multiplier or an equivalent direct
  test must be supplied for the actual matching function.
* **Band.eventualMargin** gives \(D(\Phi,x)\ge\delta>0\) eventually
  on actual match sets \(S_n\) inside a common compact set. It needs
  continuity of \(\Phi,\partial_q\Phi\) and tests only at zeros in
  \(\bigcap_N\overline{\bigcup_{n\ge N} S_n}\).
* **Band.cutoffBound** and **Band.finiteGradient** show that, given
  \(r(K)\ge d>0\), \(D(a_n,x)\le M\), \(M>0\), and the above
  positive margin, a match has nonzero \(q\)-derivative whenever
  \[
            n\ge\max\{0,\lfloor\log(M/\delta)/d\rfloor\}.
  \]
  Indeed \(e^{-(n+1)r(K)}M<\delta\), which precludes cancellation
  of both the value and the derivative.
* **Band.liftOfGrad** gives an analytic path \(K\mapsto q(K)\)
  through the given zero. **Band.regularTail** combines the steps
  under analytic matching, positive analytic rate, the limit tests,
  and uniform convergence of \(a_n,\partial_q a_n\) to a continuous
  function and its continuous \(q\)-gradient. It obtains a single
  eventual order bound on that compact set.

The bound is conditional on estimates valid from a known order.
The actual margins, convergence bounds, matching neighborhoods and
reconstruction of physical profiles on the zero set come from
separate analysis. The endpoint strips and the global topological
gluing are also external. The formal theorem therefore gives no
numerical order threshold for all-angle connectivity. The
[finite cap certificates](FINITE_PROGRESS.md) are outside Lean.

## 3. The finite maximum enclosure

[PeakEnclosure.lean](lean/PeakEnclosure.lean) treats the optimization
in [the axial recurrence](ODD_EXTEND.md#7-certified-odd-maxima-and-replay)
and the extensions to [11](ELEVEN_PEAK.md), [9](NINE_PEAK.md)
and [7](SEVEN_PEAK.md). Given a compact interval
\(I\), \(w=2\ell+1>0\) and the axial function \(G(Z)=\Gamma(0,Z)\),
**Peak.rescale** takes \(G''<-8\) and the specified differentiability
hypotheses to \(\gamma''<-8/w\) for \(\gamma(y)=G(y/\sqrt w)\).
**Peak.tangent** bounds \(\gamma\) by its tangent minus
\((4/w)(x-y)^2\). **Peak.unique** proves existence and uniqueness
of a maximizer \(x\) on a nonempty compact interval.

For a test point \(y\in I\), take \(|\gamma(y)-p|\le e_0\) and
\(|\gamma'(y)-p'|\le e_1\). **Peak.enclosure** and **Peak.peakBounds**
then prove, for \(K_n>0,\ b\ne0,\ M=K_n\exp(b^2\gamma(x))\),
\[
 p-e_0\le \frac{\log(M/K_n)}{b^2}
      \le p+e_0+\frac{w}{16}(|p'|+e_1)^2.
\]
The result holds for any such test point. Reduction of the full
profile space to this axis and interval, the curvature bound
and the two Taylor errors are supplied by the separate analytic
arguments and computations.

## 4. A long passage from the equations

[EffectivePassageODE.lean](lean/EffectivePassageODE.lean) states
the five differential equations, the algebraic constraint,
nonnegativity of \(G,L,J\) and \(|r|\le3\) on a closed interval
\([a,b]\). **Passage.speeds** and **Passage.rates** give the
pointwise bounds, and **Passage.controlledOfEquations** proves
that \(X,h,p,v,r\) are 40-Lipschitz there.

In [EffectivePassage.lean](lean/EffectivePassage.lean) take
\(c=2\gamma\ge0\) and use the energy
\[
 \min(X^2+h^2,1)+p^2+v^2+(r^2-c^2)^2 .
\]
**Passage.cellCost** integrates a fourth-power lower bound on
one side of a failed point. Each length-\(T\) cell where one of
\(|X|,|h|,|p|,|v|,\big||r|-c\big|\) reaches \(\epsilon\) costs
at least \(\epsilon^5/200\) in energy. **Passage.lengthBound**
uses a list of at least \(n-2200\) points separated by \(3/4\).
Given that list and an energy integral at most \(2.1\cdot10^9\),
**Passage.passageOfEquations** proves that
\[
       T\ge1,\quad 0<\epsilon\le1,\quad
       n\ge6\cdot10^{11}T/\epsilon^5
\]
give a closed length-\(T\) interval where all five errors are
strictly below \(\epsilon\). If \(c\ge\epsilon\), \(r\) has
constant strict sign there.

The radial comparison, the estimates producing the list and
energy bound, and the [single-trajectory comparison](EFFECTIVE_CORE.md)
remain written analysis. The passage conclusion alone gives
no matching theorem for the ends.

## 5. Conditional capture of every upper-level order-five candidate

The five new modules give 30 named results. They address the
[resonant comparison](FIVE_JACOBI.md) and the
[annular exclusion](FIVE_GLOBAL.md). The main conclusion is
**Five.chartCapture**. Given the profile estimates and chart data
below, for \(b=5/104,\ m=(1-b)/3,\ K_5=8m^3(1-m)^2(1-2m)\)
it proves
\[
 K\ge K_5\exp(-10^{-5}b^2)\quad\Longrightarrow\quad
 \sigma<.039,\qquad \sqrt{s^2+Z^2}<.012 .
\]

* [FiveEntropy.lean](lean/FiveEntropy.lean) proves a bound on
  \((1+x)\log(1+x)-x\) by differentiation. Exponential duality
  and a two-mode Bessel inequality then bound the integral of
  \(\exp(f)-1-f\) below using the two moments. This works in a
  general measure, including \(t\,dX/2\). The proof tests a linear
  combination of the two modes divided by a common upper bound on
  their squared norms.
* [FiveProjection.lean](lean/FiveProjection.lean) applies the
  weighted inequality to three fields. It derives the quadratic
  estimate, completes the square and bounds the two-mode radius.
  [FiveJacobi.lean](lean/FiveJacobi.lean) verifies the numerical
  refinements, including the kernel and flux constants, for the
  narrower \(10^{-9}\) shift. The profile, orthogonality and
  integrability assumptions, nodal inequality, mean reserve,
  Cauchy bounds and flux estimates are inputs.
* [FiveWide.lean](lean/FiveWide.lean) keeps the additive error
  for the \(10^{-5}\) shift. **Five.fullRadius** gives
  \(\sigma<.039,\ \sqrt{s^2+Z^2}<.037\). The common norm bound
  gives a slightly sharper estimate of the dual test size than
  the one used in the rational script.
* [FiveAnnulus.lean](lean/FiveAnnulus.lean) applies the higher-order
  Schwarz lemma to the remainder and excludes the full annulus
  \(.012\le\rho\le.037\). It assumes a holomorphic chart and
  polynomial on radius .045, bounds \(120(.045)^2\) and .057,
  agreement to order 31, and the real candidate's angular identity
  and polynomial upper estimate. The proof combines this with
  **Five.fullRadius** and the angular cutoff.

The derivation of these inputs from the field equations, the
interval matrix positivity checks, construction of the holomorphic
chart and computation of the Taylor data are external. Strict
concavity on the inner disk, identification of the maximizing
profile and geometric classification also remain external. The
replay therefore verifies part of the global maximum proof.

## 6. Order three from capture to attachment

Three modules give 22 named results for the [global order-three
proof](THREE_GLOBAL.md) in an abstract profile space. The cutoff
is \(K_3\exp(-10^{-4}(5/59)^2)\).

* [ThreeAnnulus.lean](lean/ThreeAnnulus.lean) assumes a holomorphic
  chart and Taylor data on radius .056, including the majorants
  and agreement through degree 36. Given a real candidate of radius
  at most .049, its angular identity and the polynomial inequality,
  **Three.chartCapture** uses Schwarz's lemma and convexity to
  place every candidate above or at the cutoff inside radius .022.
* [ThreePeak.lean](lean/ThreePeak.lean) assumes such a representation
  for every upper profile, positivity of the angular value, a
  convex real parameter plane, continuity of the realization and
  the bound \(-7\|x-y\|^2\) on the second derivative along inner
  chords. **Three.Surface.globalPeak** makes a local maximum at
  or above the cutoff the unique global maximum.
  **Three.Surface.maximum** identifies its value with the supremum
  over any subset containing it.
* [ThreeTopology.lean](lean/ThreeTopology.lean) proves path
  connectivity of nonempty completed superlevels in the chart
  range. For a set retaining all profiles strictly above \(K_3\)
  and a peak strictly above \(K_3\), **Three.Surface.attached**
  places the homogeneous seed in the closure of each retained
  upper profile's path component. **Three.Surface.angularRange**
  gives \((0,K_{\rm peak}]\) assuming continuity of \(K\), the
  peak hypotheses and that every value in \((0,K_3]\) occurs
  in the retained set.

The [volume estimate](THREE_VOLUME.md), the [chart construction](THREE_ENLARGED.md),
the Taylor and curvature data, existence and identification of
the local peak and the continuation assumption remain external.
The exact counts of arcs, slope ratios and signs also use
arguments outside these modules.

## 7. Order one and two rational certificates

Eight modules give 23 named results. They treat the original
\(K\ge K_1(1-.002b^2)\) proof and a separate variance test.
Here \(h=\langle G/m-1\rangle/b\) is the unshifted mean and
\(b=5/26,\ m=7/26\).

* [OneVariance.lean](lean/OneVariance.lean) and
  [OneBarrier.lean](lean/OneBarrier.lean) give the two-mode
  comparison and the deduction of \(h\le.0196\) when the centered
  norm is at most .175, under the [variance test](ONE_ATTACHMENT.md#4-a-stronger-variance-bound-for-upper-levels)
  and mode hypotheses. **One.outside** gives the associated lower
  bounds on standard deviation and oscillation if \(h>.0196\).
  This is separate from the all-level .085 attachment argument.
* [OneResidual.lean](lean/OneResidual.lean) proves the comparison
  principle for three nonnegative errors with additive residuals
  at most \(10^{-20}\). [OneGrid.lean](lean/OneGrid.lean) proves
  integer inequalities imply real bounds on a rectangle.
  [OneCover.lean](lean/OneCover.lean) checks coverage by induction
  on a subdivision tree, allowing empty cells proved impossible
  by the squared norm bound.
* [OneCells.lean](lean/OneCells.lean) verifies 88 leaves for
  the variance calculation, including three empty cells.
  [OneCapCells.lean](lean/OneCapCells.lean) verifies 154 for
  [the confinement calculation](ONE_CAPTURE.md#4-comparing-to-any-real-solution),
  including six empty cells. Both proofs use kernel evaluation
  of integer inequalities. These independent subdivisions use a
  single update and explicit multiplier witnesses. **One.Grid.residual**
  and **One.Grid.capResidual** bound all three errors by
  \(2\cdot10^{-18}\) under the scalar profile hypotheses.
* [OneCap.lean](lean/OneCap.lean) proves **One.Cap.meanBound**.
  Given the nodal sign, integrated corrected sign, positive weight
  and correction bound of [the matrix comparison](ONE_COMPARISON.md),
  it proves \(h<.0196\). **One.Cap.entropySize** and **One.Cap.start**
  derive the initial norm and radius bounds from scalar estimates.
  **One.Cap.corner** bounds the complementary norms by .195 and
  .022 when the radius is at most .075.

The operator, entropy and polynomial input estimates, nodal
argument, matrix generation and positivity, angular exclusion,
chart and global maximum for the actual order-one profiles are
outside these modules. The [wider interval](ONE_WIDE.md) uses
different constants and a separate, external comparison.

## 8. Attachment from uniqueness at prescribed slope

[StripAttachment.lean](lean/StripAttachment.lean) proves five
results for the [slope argument](STRIP_ATTACHMENT.md). **Strip.deficit**
and **Strip.belowSeed** compare the two normalized homogeneous
angular constants. For one fixed sign, **Strip.onPath** takes a
continuous path between the resonances, continuity of the log
slope ratio along it, strict bracketing by the two endpoint values,
and uniqueness of each central ratio. It proves every central
profile is on that path. **Strip.attached** places the entire
path in the closure of its signed path component.
**Strip.detached** excludes the central interval for a profile
whose component closure misses the first resonance.
The continuation theorem, endpoint estimates and construction
and uniqueness of profiles at prescribed ratio are external.

## 9. Order zero

Three modules give 24 named results.

[ZeroEntropy.lean](lean/ZeroEntropy.lean) proves the obstruction
to \(K=0\) from the two flux derivatives, endpoint energy identities,
positivity and slope signs. The difference of the two fluxes
would be strictly decreasing and its endpoint values contradict
that ordering. The module also proves the logarithmic dual estimate
by differentiation and the pointwise entropy lower bound.
**Zero.centered** derives the integrated entropy bound of
[the original variance proof](ZERO_ATTACHMENT.md#5-consequence-for-the-angular-interval)
at \(0\le\eta\le1/18000\). It assumes the stated integrability,
positivity and retention estimates, centered multiplier moments,
flux bound and integrated matrix inequality.

[ZeroDisk.lean](lean/ZeroDisk.lean) turns that bound into the
second moment estimate and \(\operatorname{sd}(G)<.015\), using
\(G\le1\) and the variance comparison. The projected Cauchy
inequality and moment bounds give radius below .096. A complex
Schwarz estimate, conditional on the analytic chart, degree-46
Taylor data and polynomial bounds, gives \(\Phi\le-3\rho^2\).
**Zero.capture** concludes \(\rho<.02\) for the
[earlier cutoff](ZERO_DISK.md) \(6533637/235298000\).

[ZeroWide.lean](lean/ZeroWide.lean) treats the [larger interval](ZERO_WIDE.md)
\(K\ge650133/23529800\). **Zero.Wide.capture** starts with
\(\rho\le.18\), the entropy flux identity, integrability,
bounds on the flux and projected moment, the projected Cauchy
inequality, the normalized value of \(\Phi\), and holomorphic
mean and angular charts with degree-62 polynomial estimates.
It proves both Schwarz remainder estimates, the two reductions
using the mean and the three annular exclusions, obtaining
\(\rho<.116\). [The external verifier](zero_wide.py) checks
the five polynomial bounds in **Zero.Wide.Jets**. They remain
inputs to Lean.

These deductions do not construct the profiles or the chart
from the field equations. The retained matrix signs, the nine
interval comparisons for the wider entrance radius, identification
of the Taylor polynomials, derivative bounds, curvature and global
geometric deductions are still external.

## 10. High-order slope counts

[OverlapSlope.lean](lean/OverlapSlope.lean) verifies eleven steps
of [the directional curvature argument](OVERLAP_SLOPE.md).
In the namespace `Overlap`, the open-unit-disk Cauchy estimate
is proved by taking a limit of inner circles. Given the chain-rule
identity in `Disk` for a normalized disk restriction, the first two
derivatives give the angular and slope Hessian bounds 19.3
(including the central error) and 18.2.

At a possible alignment the inputs include the two comparisons in
`Alignment` from the angular entropy and log-slope estimates.
The proof obtains \(|v_s|<.04\), angular curvature above 9.8,
gradient norm below .353 and positive relative rotation. It
also proves that a continuous real function crosses a given value
at most once if its derivative is positive at every encounter.

Finally `Lift.two` uses a continuous real lift in units of \(\pi\),
cut with initial value in \((-1,0)\), increment 2 and the stated
derivative formula at integer hits. The only hits are a single 0
followed by a single 1, both transverse. No global monotonicity of
the lift is assumed. Construction and control of the complex disks,
the two chart comparisons, the lift and its degree, and the passage
from the crossings to the geometric tables are external.

## 11. Overlap of consecutive orders

[AdjacentCaps.lean](lean/AdjacentCaps.lean) proves the strict
comparisons for [the first neighboring overlap](FINITE_PROGRESS.md#exact-overlap-of-neighboring-intervals)
directly over the reals. Define \(x=n+3,\ D(x)=3x(x+1)-8\).
Use the actual seed \(K_n\) from \(b=10/D(x)\).
For the seven initial integer cases, the polynomial comparison
uses the conservative next endpoint \(K_{n+1}(1-3b_{n+1}^2/500)\),
which is no larger than the tabulated lower endpoints. For
\(10\le x\le1\,500\,000\), the resulting Lean theorem is
\[
 K_n\exp(225/x^9)<K_{n+1}\exp(-b_{n+1}^2/100000).
\]
For \(x\ge1\,500\,001\) it proves
\(K_{n+1}\exp(-b_{n+1}^2/100000)<K_n\).

The implementation uses a different positivity proof from
[the SymPy check](adjacent_caps.py). Scale the seeds by the common
factor \(729D(x)^6 D(x+1)^6/32\), giving \(P,Q\). For the first
real interval use \(t=x-10\) and subtract
\[
 (1499990-t)(531441t^{32}+182815704t^{31})
\]
from \(1000D(x+1)^2((Q-P)x^9-225Q)-x^9 Q\). This subtracts a
nonnegative quantity, and the remaining polynomial has only
positive coefficients. For the unbounded interval the shift
\(x-1500001\) suffices. Lean checks both expansions, signs and
exponential comparisons. The analytic peak enclosure and the
validity of the counting intervals remain separate inputs when
applying these inequalities to the geometry.

## 12. Shooting and fixed axis values

[UniformShot.lean](lean/UniformShot.lean) proves seven results used in
[the single shooting proof](UNIFORM_SHOT.md). They include the
regular ratio identity, the terminal collinearity equivalence and
the phase velocity at a crossing. A continuous real lift crossing
the integer levels with strictly positive derivative there hits
each intervening integer exactly once. The comparison lemma and
two mean-value arguments give the time bound
\(32(n+1)+166+11B\) including four units for the two ends, given
the stated orbit equations, velocity bounds, phase increment and
variation of \(U\). In the application \(B=\log(560/K)\). The
construction of the lift is external. Section 13 covers the endpoint contractions.

[FixedAxis.lean](lean/FixedAxis.lean) proves three results for
[the fixed-axis theorem](FIXED_AXIS.md). Given disjoint open lower
and upper alternatives on a closed interval, the solution predicate
on their complement, the endpoint tests at every order and the
inclusion of order-\(n\) roots in the next lower alternative,
there is a greatest solution at each order. These greatest roots
form a strictly increasing sequence. The cap analysis establishing
the partition for the actual equations, the [interval test](SHOT_EXAMPLES.md)
and the asymptotic count have separate proofs outside Lean.

## 13. Endpoint integral equations

The five modules below contribute 38 named results. They handle the
specific integral operators in [the regular shooting construction](UNIFORM_SHOT.md#2-one-regular-equation-at-both-axes)
and [the divided example calculation](SHOT_EXAMPLES.md#initial-series).

* [AxisVolterra.lean](lean/AxisVolterra.lean) defines the four-component
  integral operator on continuous complex functions over a compact
  convex domain. Three coordinates integrate from the chosen start.
  The last integrates radially from zero with weight \(z^2\). It
  proves the mass, norm estimate, contraction and uniqueness.
* [AxisEstimate.lean](lean/AxisEstimate.lean) proves the denominator
  guards and the bounds for the two actual fields. The regular map
  for data bounded by \((5/4,7,64)\) has contraction constant at most
  \(1/8\) on the forward disk and reverse segment of radius \(1/1024\).
  The divided map for data bounded by \((1/2,1/10,1)\) has constant at
  most \(9/10\) on the forward disk of radius \(1/256\).
* [AxisHolomorphic.lean](lean/AxisHolomorphic.lean) proves holomorphy
  in the forward disk variable by preservation of a closed space of
  holomorphic functions under integration and fixed point iteration.
* [AxisTaylor.lean](lean/AxisTaylor.lean) uses Cauchy's estimate to
  control the series tail. At \(1/1024\) the divided degree-62
  remainder is at most \((4/3)4^{-63}\) in the normalized norm.
* [AxisInverse.lean](lean/AxisInverse.lean) proves that data with
  bounds \((1,6,50)\) pass the cut guards and that the backward
  solution recovers the entire restricted regular germ and the three
  initial values. It proves the equations for the first three
  derivatives and the derivative of the weighted last coordinate
  on the real segment. It also proves \(h(0)=-10/3\),
  \(|h+10/3|<1/5\), negativity of the real part and reality at
  real points for real fields.

Joint analytic dependence on the input parameters, the numerical
Taylor recurrence, interval evaluation of the flow and events,
and identification with the global geometry still use external
arguments. The new [angular graphs](ANGULAR_SECTIONS.md) and
[near-endpoint diagram](BOUNDED_CAP.md) have no end-to-end Lean
verification.

## 14. One step of the polynomial flow

[MiddleStep.lean](lean/MiddleStep.lean) and
[MiddleContinue.lean](lean/MiddleContinue.lean) address the
[interval flow](SHOT_EXAMPLES.md#interval-flow) for five real
coordinates. Time is scaled to \(t\in[0,1]\), and the amplitude
is a parameter in the field \(F_m\). The 27 declarations include
the following results.

* **recurrence_step** uses the supplied exact coefficient identities
  to cancel the low terms in \(P'-hF_m(P)\). A row bound \(D\) on
  the remaining coefficients gives a defect at most \(hDt^n\).
  **flow_lip** proves a Lipschitz estimate on the coordinate box
  from explicit row inequalities.
* **exists_step** constructs a solution with initial value \(P(0)\)
  on the whole step. It clips the input coordinates to obtain a
  bounded globally Lipschitz field, then applies existence and a
  Grönwall bound. The error is at most
  \(e^{hL}hD/(n+1)\) throughout, where \(L\) is the box Lipschitz
  bound. The strict radius test and the coefficient bounds keep
  the solution inside the box, where clipping has no effect.
  **continue_step** identifies the solution with any earlier
  solution on a common initial interval.
* **perturbed_step** and **nearby_step** give stability on that
  same closed interval as the amplitude and initial data vary.

## 15. Polynomial coefficients and finite grids

[MiddlePolynomial.lean](lean/MiddlePolynomial.lean) supplies the
coefficient identities used in §14 for the polynomial vector field
in the [shooting examples](SHOT_EXAMPLES.md#interval-flow).
The 17 new declarations include the following steps.

* **field_coefficients** proves that the five components of the
  field on the degree-\(n\) polynomial have no terms above degree
  \(2n\). Polynomial multiplication gives each quadratic term
  by finite convolution.
* **jet_recurrence** and **jet_unique** prove that the five update
  rows recursively determine the polynomial from the initial state.
  **jet_data** supplies the resulting coefficient identities to the
  one-step theorem. **polynomial_step** now needs only the inequalities
  in **Checks** for this polynomial, including the strict error margin,
  box, coefficient tail and Lipschitz bounds.

[MiddleChain.lean](lean/MiddleChain.lean) adds 14 declarations.
**Linked** requires the checks for every initial state in the input
set, inclusion of the polynomial with its error bound in the
allowed sets throughout the step, and inclusion in the next input
set at the endpoint. The allowed set may depend on the starting
state and time. **chain_steps** changes back to physical time and
joins the solutions into one trajectory over any finite grid with
strictly positive, possibly unequal steps. The derivatives agree
at each join. **solves_unique** and **solves_prefix** prove uniqueness
on the common interval. **chain_enclosures** consequently transfers
all the certified inclusions to any solution with the correct initial
state.

These proofs do not establish the numerical inequalities and set
inclusions for the specific Arb runs, the event tests or the
geometric identification. The new [order-zero](ZERO_BLOCKS.md)
and [order-two](TWO_MOMENT.md) arguments, [finite vertex estimates](FINITE_VERTICES.md)
and [C–C counts](CC_ORDER_ELEVEN.md) are also outside the replay.

## 16. Replay

Run `python3 lean/verify_projection.py` with the project toolchain and
the Mathlib checkout used by [the verification scripts](lean/README.md).
The [driver](lean/verify_projection.py) checks the Lean version, Mathlib
commit, dependency manifest and dependency revisions. It builds the
39 modules in a temporary directory with warnings treated as errors,
checks the axiom sets of the 252 named declarations, runs Lean's
kernel checker, exports their dependencies and replays the export in
Lean and Nanoda. The [recorded run](lean/results/full_projection.txt)
uses only propositional extensionality, classical choice and quotient
soundness. It does not require the gated benchmark file.
