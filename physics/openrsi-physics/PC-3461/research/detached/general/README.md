# Where the integral sign holds and where it reverses

**The original radial sign rule is false.** The [order-eight certificate](reversal.md)
shows a strict reversal and at least three hits at fixed \(g,D/p\).
The [large-order proof](limit_sign.md) gives repeated reversals on
the Kerr-attached family at each fixed interior angular level.
The [positive integral representation](jacobi_sign.md) holds locally
near every admissible affine resonance of every order.

This concerns the negative cosmological constant classification
with ordered axes, free slope ratio and \(K>0\). The connectivity
question concerns the entire signed locus **as \(K\) varies**.
Repeated hits can belong to a single connected component.
The first order where detachment is still possible is four.

## The single derivative at fixed initial curvature

Choose the left end by \(g_L|W_L|\ge g_R|W_R|\) in unit inward
coordinates. Vary only \(G'_L\), keeping \(G_L,G''_L\) fixed.
The [connectivity criterion](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity)
asks for a nonzero return derivative on every selected non-affine
match, including both choices at a tie. The predicted sign is
\(W_R\mathcal D<0\). This remains **open**.

* [Uniform localization](curvature_zero.md) confines every possible
  failure to \(\lvert\log(k_R/k_L)-(n+1)\pi\gamma/\omega\rvert\le C\).
  This uses a signed log ratio. The constant is independent of
  \(n,K\), with no numerical bound yet. All sufficiently high-order
  score ties therefore pass in both orientations.
* [High-order equivalence](curvature_extremes.md#4-a-single-limiting-inequality-for-uniform-high-order-positivity)
  reduces eventual nonvanishing **uniformly over all positive levels**
  to a weak inequality on stable half-lines. It is enough that
  \((\partial_p+2(1-g)\partial_D)\Phi\ge0\) on the stable surface.
  A negative value there would force selected zeros at every
  sufficiently high order at the same level. A zero of the finite
  derivative by itself would not prove detachment.
* In the \(K\to0,\ n\to\infty\) limit, interval proofs cover
  [the entire \(g=0\) face](curvature_zero.md#4-the-entire-stable-face-with-vanishing-initial-warp)
  and [parts of both \(g>0\) faces](curvature_transverse.md#3-coverage).
  These statements concern the limiting stable caps. The width
  of their extension to finite orders and positive \(K\) is unknown.
* [Finite-profile comparison](curvature_comparison.md) gives two
  cap estimates and a sufficient three-equation test on the middle
  interval. The integrand itself can be strictly negative on a
  subinterval even at a selected order-four solution with positive
  total integral.
* [Five exact score ties](curvature_search.md) pass at
  \(K=3/125\) and orders \(0,2,4,6,8\). An independent numerical
  search retained 3,744 selected presentations without a reversal.
  It left 3,825 indicated crossings unpolished or rejected.
  The scan cannot establish a uniform sign.

These are written and computer-assisted proofs outside Lean.
Even an affirmative solution of the limiting inequality would
still leave the finite orders below the resulting threshold.

## The limiting half-line inequality

**Open globally.** Write \(g=G(0),\ S=-G_{xx}(0),\
P=G_x(0)+2g(1-g),\ D=K/(2gP)\), \(K=8m^3(1-m)^2(1-2m)\),
\(\gamma^2=3m-1,\ 1/3<m<1/2,\ t=g^2P/(2m^3(1-m))\).
The target is \(X\Phi\ge0\) with \(X=\partial_P+2(1-g)\partial_D\).
Here stability means convergence of the spatial ODE to \(E_+\).

The [two-point theorem](halfline_order.md) makes the weak sign
equivalent to uniqueness of a regular stable half-line with prescribed
\(g,S\), allowing \(K\) to vary. It gives a test for failure using
two finite integrations and no derivative. On 2,310 fixed lines
the interval solver certified 512 existence brackets and found no
reversal at the tested slopes. The [existence and uniqueness region](halfline_order.md#5-a-region-of-existence-and-uniqueness)
uses \(b=g+S/(2(1-g))\). For \(S\ne0\) there is at least one
solution if \(0<b<g(4-6g)\) and at most one if \(g^2b\ge7/128\).

Each row below independently implies the **strict** sign. These
are written or computer-assisted results outside Lean.

| Angular condition | Initial data | Proof |
|---|---|---|
| All \(K\) | \(-\log t\le\gamma^2/10000\) | [Analytic comparison](halfline_comparison.md) |
| \(0<\gamma\le121/4096\) | All stable shots | [Upper strip](halfline_comparison.md#5-the-whole-upper-strip) |
| \(0<K\le2934855/67108864\) | \(t\ge13/16\) | [Regular-axis grid](halfline_interval.md#3-regular-axis-interval-coverage) |
| \(0<K\le675/16384\) | \(t\ge7/16\) | [Same grid, including additional bands](halfline_interval.md#3-regular-axis-interval-coverage) |
| All \(K\) | \(g^2P\ge7/128\) | [Consequence of the two rectangles](halfline_order.md#5-a-region-of-existence-and-uniqueness) |
| All \(K\) | \(\min(g+P,g+D,P+D)\le2^{-24}\) | [Three vertex passages](halfline_vertex.md) |

![Regular-axis tiles and the full upper strip for the positive half-line derivative](halfline_coverage.png)

The [plot](halfline_coverage.py) shows sufficient conditions in
\((K,t)\), with \(A=2m^3(1-m)\). Its gray area includes parameters
that may admit no stable shot. The percentages measure only the
length of the angular interval conditional on the indicated \(t\).

Thus a negative example must lie below the volume thresholds and
outside the vertex regions. The double-end estimates and limiting
face results above also apply, with some neighborhood widths still
unknown. A separate [scalar comparison and numerical search](halfline_search.md)
found \(X\Phi>0\) numerically in 20,635 retained cases at 82 angular
levels. It left 357 attempts inconclusive.

## Adaptive endpoint tests

There are three ways to choose a presentation. All use the left
axis for initial data and the right axis for the integral variation.
They have different requirements at a tie.

| Choice | What has been proved |
|---|---|
| Larger slope on the right | The [upper angular strip](adaptive_limits.md) has the desired sign at every order. Its width is unknown. At [every odd global maximum](adaptive_probe.md#equal-slopes-at-every-odd-global-maximum) the response ratio is exactly \(1/2\). For connectivity one must also handle [equal slopes](equal_switch.md#3-what-is-needed-if-one-selects-by-slope-alone). |
| Larger \(g_i\lvert W_i\rvert\) on the left | [One nonzero derivative](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity) suffices for connectivity, varying only \(G'_L\) at fixed \(G_L,G''_L\) in unit inward coordinates. This test applies at a maximum even if the component reaches arbitrarily small \(K\). |
| Larger \(\lvert c_i\rvert\) on the left | The [modified two moments](moment_obstruction.md) exclude a supporting maximum on every fixed compact interior angular band at sufficiently high orders. The [selected coordinate](selected_shape.md) has exactly two peaks and one interior minimum on each signed arc there. |

The [original moments](support.md) vanish simultaneously at many
strict local maxima on the attached family. Their nonvanishing
cannot serve as a universal proof. The modified tests avoid that
particular obstruction. Neither has been proved over every order
and angular level.

The [order-eight reversal](adaptive_probe.md#certified-values-at-the-order-eight-reversal)
passes the larger-slope and third-derivative tests. The
[two order-four certificates](equal_switch.md#4-an-interval-test-at-a-switch-of-order-four)
separate the slope and modified-moment switches. In the
[broader scan](adaptive_probe.md#numerical-test-away-from-the-upper-region),
898 of 1,416 attempts passed the numerical checks, with no
failures of either of the first two rules among those retained.
The remaining 518 attempts were inconclusive. The search can miss
additional intersections.

## The sign test

Choose either axis as the start of a shot and give it unit inward
slope. At a regular non-affine solution take the derivative under
\[
       (G_0,P_0,K)\longmapsto(e^t G_0,e^{-2t}P_0,K).
\]
Keep the initial position fixed and continue to the moving opposite
zero of \(Q\). In taking the derivative allow that end to become
singular. Set
\[
       I_L=\int P/G\,dx,\qquad I_J=\int K/(GP^2)\,dx,\qquad
       W_0=(G_{xxx}/G)(0)
\]
in the inward volume coordinate. The subscripts on these integrals
name the densities. A dot denotes the derivative at \(t=0\).

The proposed inequality, originally for both orientations, was
\[
                     \boxed{\,W_0\,\dot I_L<0\,}.                 \tag{1}
\]
The stronger numerical pattern \(0<\dot I_J/\dot I_L<1\) also
fails. [Simple poles of the ratio](limit_sign.md#3-folds-poles-and-multiple-hits-for-the-proposed-rays)
occur at high orders.

**One explicit reversal.** Take the left jets \(g=0.002,\ D/p=1.94672598\).
On this ray the two open sides of the order-eight equation
alternate low, high, low, high at the four exact \(p\)'s
0.253852370, 0.253852375, 0.253852420 and 0.253852650.
The [interval proof](reversal.md) isolates a downward crossing
in the middle gap at \(K\approx0.00050179611761146\). Starting
the integral variation at the right axis with unit inward slope gives
\(-.569<W_R<-.568\) and \(-466300<\dot I_L<-466000\).
This disproves even a non-strict universal
inequality and excludes a globally positive representation for
the signed response. Order eight is a witness. The least order
of failure is unknown.

## The integral representation

Work on the volume interval \([-1,1]\), \(k_R=-Q_x(1)\), and
distinguish \(W=G_{xxx}/G\) in this coordinate from the unit
inward value \(W_R=-k_R^3W(1)\). Take the response from the
right at unit slope. Set \(ds=dx/\sqrt Q,\ Z=Q^{7/4}W\) and
\[
 V=\frac{35}{2}G-\frac52-\frac{35}{16}\frac{Q_x^2}{Q}.
\]
For the variation \(\delta=p\partial_p+D\partial_D\) from
the **left**, holding \(g\) and proper time fixed, every regular
non-affine match obeys
\[
  \boxed{\displaystyle -\frac{\dot I_L}{W_R}
          =\frac{\int Z^2\,\delta V\,ds}{k_R^7 W(1)^2}.}
\]
The [Wronskian proof](jacobi_sign.md#1-an-exact-formula-before-taking-limits)
keeps the singular boundary contribution at the far end. This
is a signed integral in general.

* [Near every affine bifurcation](jacobi_sign.md#5-positive-integrands-on-the-non-affine-neighborhoods),
  subtracting a tangent to the matched sheet preserves the integral
  and makes the adjusted potential variation strictly positive
  throughout the open interval. This works separately for both
  jet derivatives, proving the ratio bounds too.
* [Near the homogeneous seeds](pencil_sign.md), the unadjusted
  variations at fixed proper distance from the initial end already
  have positive weights. The proof gives pointwise estimates in
  terms of Legendre polynomials.
* [At high orders on compact angular bands](limit_sign.md#5-a-positive-sign-after-selecting-the-larger-slope-axis),
  starting the response at the larger-slope axis restores (1)
  away from the extremes of the slope range. There is a
  [remaining derivative test](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
  near those extremes. No global selected-axis assertion is proved.

The [homogeneous calculation for arbitrary order](seed.md)
evaluates the limit of \(-\dot I_L/W_0\) at the seed. This limit
grows as \(729(n+3)^5/62500\) at high orders. The size of each
neighborhood is unspecified. There is also a [parity rule](seed.md#1-a-normal-to-the-sheet)
for the angular gradient there.

## What the sign would imply at a particular order

**Theorem.** At any fixed order the following are equivalent.

1. \(\dot I_L\ne0\) at every ordered non-affine solution of that order.
2. Equation (1) holds at all of them.
3. In initial data \(g=G(0),\ p=P(0),\ D=K/(2gp)\), **every**
   \(0<g,q<1\) gives exactly one completed solution on the ray
   \[
               p=(1-q)w,\qquad D=qw,\qquad w>0 .
   \]
   At each non-affine solution the divided shooting equation is
   transverse in \(w\).

The resulting completed surface, with the affine resonances included,
is a continuous graph over the open square, analytic away from those
resonances. Both signed non-affine loci are path connected and
approach Kerr. No hypothesis on radial transversality **at** a
resonance is required. The values of \(K=2gq(1-q)w^2\) for fixed
\(g,q\) strictly increase from order to order when the rule holds
at those orders, by [nesting](../../../AXIS_PARITY.md#1-three-cuts-with-g-held-fixed).

Connectivity alone can hold even when radial transversality fails.
[Two vanishing moments](support.md) give a weaker requirement for
detachment, allowing folds. The [upper-fold test](experiment.md)
provides another way to allow radial tangencies. The [rank criterion](variation.md)
addresses critical points of \(K\), which require separate analysis.

### Proof of the equivalence

Use the left end for the ray, and **the right end** for (1).
Thus \(W_0=W_R\) in that test. At a match let \(\tau_R\) be
the right exponent angle of the shot from the left. By the
[opposite-end formula](variation.md#all-three-derivatives-from-one-opposite-end-field),
\[
  2\sqrt3\,k_R\,w\partial_w\tau_R
    =2\sqrt3\,k_R(p\partial_p+D\partial_D)\tau_R
    =(\dot I_L-\dot I_J)+\dot I_J=\dot I_L .                  \tag{2}
\]
Use a common volume scale on both sides, for example \(k_R=1\).
The angle of the cap is independent of the scale. This derivative
is nonzero exactly when the [divided shot](../../../UNIFORM_SHOT.md)
is transverse at a non-affine return. In particular 3 implies 1.

Suppose 1 holds. There is no detached component, since at a maximum
of \(g\) on one both \(p,D\) partials would vanish. Existence of
this maximum, even for a component approaching \(K=0\), follows
from the [boundary argument](support.md#a-supporting-plane-in-the-initial-jets).
Each sign is therefore connected. Indeed a path from any non-affine
point to first contact with the resonance curve approaches its local
sheet on that sign. The [local bifurcation charts](../../../ADS_RAYS.md#1-local-and-global-control-of-the-sets)
on the connected resonance curve join all those same-sign sides.
It follows that \(W_R\dot I_L\) has a constant strict sign on
each signed locus. The [seed calculation](seed.md) fixes that
sign at both sides of the homogeneous resonance. This proves 2.

To prove 3, use the [two open sides](../../../NODAL_DOMAINS.md#2-two-open-sets-for-each-order)
of the completed equation. A simple crossing goes from low to high
with increasing \(w\) exactly when \(W_R\dot I_L<0\). To check
this, fix a cut near the right end after all \(n\) interior zeros.
In the left-to-right coordinate the reference \(W\) there has sign
\(-\operatorname{sgn} W_R\). On nearby singular returns the sign
at the far end is \(-\operatorname{sgn}\tau_R\) by the cap exponent
formula. There is at most one further zero. Hence the high side
has \(\tau_R W_R<0\). Now apply (2).

Under 2 every ray without an affine mark has exactly one hit.
Existence follows from [axis parity](../../../AXIS_PARITY.md).
Consecutive hits cannot both cross from
low to high since the two sides partition the complement. Rays
through a mark have at most one affine candidate because
\(3W_L/10=2(1-g)((1-q)w-g)-qw\). If there were also a non-affine hit
on such a ray, it would persist on a neighborhood of the base
point by transversality. Arbitrarily near the affine mark are
non-affine solutions on the local bifurcating sheet. Their
projections contain open sets by transversality there, and some
project off the analytic resonance curve, whose image has empty
interior. This would give two distinct hits away from the curve,
a contradiction. This proves 3. The projection is proper over
compact subsets of the square by [axis control](../../../AXIS_PARITY.md#1-three-cuts-with-g-held-fixed)
since \(p,D\) cannot vanish together at an interior limiting \(g\).
Its continuous inverse gives the claimed graph. The argument from
1 gives signed path connectivity.

## What the stronger ratio inequality would give

At a transverse non-affine hit put \(y=\log(q/(1-q))\). At fixed
\(g\) differentiate \(\log K\) along the fitted graph. By (2),
\[
 v=\partial_y\log K=
 \frac{p\,\partial_p\tau_R-D\,\partial_D\tau_R}
      {p\,\partial_p\tau_R+D\,\partial_D\tau_R}
 =1-2\frac{\dot I_J}{\dot I_L}.
\]
Hence the stronger pattern \(|v|<1\) says precisely that
\(\partial_q p<0\) and \(\partial_q D>0\) at fixed \(g\).
Indeed \(\partial_y\log p=(v-1)/2,\ \partial_y\log D=(v+1)/2\).
This is stronger than
radial transversality. The [large-warp theorem](../../../AXIS_PARITY.md#6-an-entire-fixed-warp-diagram-near-g1)
already gives these monotonicities for \(g\) near 1 at each fixed order.

If both conjectured inequalities hold on all the non-affine
solutions of one order, then at fixed \(g\) each of \(p,D\)
individually determines **at most one** completed solution of that
order. Indeed the derivative signs imply strict monotonicity on
the whole \(q\)-interval by continuity across affine marks. For
fixed \(g\) these marks are isolated in the interior. The left
warp on the connected analytic resonance curve is nonconstant,
since its tilt derivative at the homogeneous seed is \(-b\ne0\)
in the [affine coordinates](../../../BIFURCATION.md). Properness
then gives only finitely many marks on each compact \(q\)-interval.

In fact the [fixed-axis parity table](../../../AXIS_PARITY.md#1-three-cuts-with-g-held-fixed)
would then give the **exact** two counts
\[
 \# S_n(g,p)=\mathbf1_{g<A_n(p/g)},\qquad
 \# S_n(g,D)=\mathbf1_{g<B_n(D/g)}.
\]
Here \(A_n,B_n\) are the two zero-angular boundary graphs in that
table. The two projections from the square are continuous injections,
so their images are open by invariance of domain. At each hit all
nearby cuts therefore have exactly one hit. This excludes the
even-parity region and its boundary, while odd parity forces a hit.
This is compatible with the four intersections in the ordinary
plane at fixed \(K\), where \(D=K/(2gp)\) varies.

## Why the original samples missed the reversal

The [two-cut numerical experiment](experiment.md#5-numerical-test-beyond-the-solved-orders)
found positive radial derivative and \(|v|<1\) at all 13,875
sampled roots, at orders 0–12, 14 and 16. The minimum observed
\(1-|v|\) was 0.062116088 on that mesh. Each run seeks **one**
crossing per ray. It can miss a pair of additional crossings or an
isolated tangency. In particular a first simple crossing is
automatically upward. The certified example has three hits in
a \(p\)-interval only \(2.8\cdot10^{-7}\) wide, at a base point
off this mesh.

The [fixed-\(K\) check](census_response.py) avoids selecting roots
by radial bisection. It differentiates all 33,912 previously stored
[census solutions](../../census.md) at orders 0–5, retaining both
words of the stored coefficient. Both jet partials of the divided
phase were positive throughout, with minimum \(1-|v|>0.001103\)
and maximum absolute phase residual below \(8.8\cdot10^{-10}\).
The root selection is different here. The underlying integration
code is shared, and the census can miss additional families.

A separate stress test approaching the faces of the square tried
2,720 rays at orders 0–16. Of these 2,615 passed the same residual
checks as the main mesh. All accepted roots had both signs as
predicted, with the minimum \(1-|v|\) down to \(1.41\cdot10^{-6}\).
Of the remaining 105 trials, 25 failed to return a valid root
and 80 missed a residual tolerance. They are inconclusive. In
particular, the ratio should not be assumed to stay uniformly
away from 0 and 1 on the whole square.

## Unconditional results and checks

* [Mode rigidity](projective.md) proves that the shape of either
  normalized oscillation mode determines the whole profile, and
  gives a potential comparison at equal order.
* [Uniform phase](phase.md) gives a bounded error in the phase
  accumulated on the long central interval, independent of order
  and \(K\), with explicit though large constants. It also improves
  the order bounds for the interior approximation. These are not
  an effective connectivity cutoff.
* [Failure of convexity](experiment.md#3-a-straight-line-has-at-least-four-matches-at-every-order)
  shows that at each order a single straight line in the usual
  \((g,p)\) plane can have four hits on the attached sign at the
  same small \(K\). The ray conjecture uses different coordinates
  and varies \(K\).
* [Support test](support.md) and [Jacobi reduction](variation.md)
  derive necessary cancellations on any additional component.
  The [modified test](moment_obstruction.md) treats the known
  cancellations on the attached component.
  [The fold and ridge conditions](experiment.md) remain conditional
  tests at individual orders.

Run from the project root, with Python assertions enabled, SymPy,
python-flint, NumPy, SciPy, Clang C++17 and the existing census.

~~~sh
python3 -B research/detached/general/reversal.py
python3 -B research/detached/general/adaptive_probe.py
python3 -B research/detached/general/adaptive_probe.py --scan
python3 -B research/detached/general/adaptive_limits.py
python3 -B research/detached/general/equal_switch.py
python3 -B research/detached/general/moment_obstruction.py --probe
python3 -B research/detached/general/limit_sign.py
python3 -B research/detached/general/jacobi_sign.py
python3 -B research/detached/general/pencil_sign.py --numerical
python3 -B research/detached/general/seed.py
python3 -B research/detached/general/seed_numerical.py
python3 -B research/detached/general/projective.py
python3 -B research/detached/general/phase.py
python3 -B research/detached/general/variation.py
python3 -B research/detached/general/variation_numerical.py
python3 -B research/detached/general/support_numerical.py
python3 -B research/detached/general/experiment_cert.py
python3 -B research/detached/general/experiment.py --jobs 8
python3 -B research/detached/general/census_response.py
python3 -B research/detached/general/experiment.py --edges --jobs 8
~~~

The differential identities have symbolic checks. The phase constants
have rational checks. The order-eight reversal uses Arb and Acb
enclosures, including a derivative bound. Both order-four switches
use Arb enclosures of the two half-profiles. The analytic arguments
and interval certificates here are outside Lean.
