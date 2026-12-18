# Testing for detached components by varying the angular constant

The [all-order comparison with Kerr](general/structural_slope.md)
gives a single necessary test. Every detached component contains
a local maximum of \(K/K_{\rm aff}^{\sqrt2}\), where \(K_{\rm aff}\)
is computed at the same two slopes. At every fixed order, these
maxima can occur only on a compact subset of the non-affine
interior. The [finite-profile tests](general/README.md#an-all-order-test-using-kerr-at-the-same-slopes)
give first and second derivative conditions there. A [strict
interior maximum at order four](general/hessian_census.md) passes
both conditions. [Further strict maxima](general/hessian_vertex.md)
occur on Kerr-connected components at every sufficiently large
order. Thus the test alone cannot settle connectivity. The
[modified comparison](general/README.md#the-modified-comparison)
eliminates these examples. It has [no maxima near the top](general/tilt_top.md)
across all orders. The [three limiting curves](general/ends.md)
now exclude maxima in a common small-\(K\) interval at every order.
Together the estimates exclude maxima throughout the angular range
for sufficiently large orders. There is no numerical order cutoff.
The first unresolved order for connectivity remains four.

At [order four](general/README.md#order-four), every possible maximum
of the modified comparison has a representative in
[87,645 boxes of initial data](general/four_exhaust.md#additional-test-for-order-four-maxima).
Only 837 reach the face \(g=0\). The [length bounds](general/four_length.md)
give a finite integration time on every positive angular band.
The [upper strip](general/four_capture.md) excludes stationary points
on the top \(1/16384\) of the angular range. The [two verified
families](general/four_patch.md) at smaller angular constants include
the known saddle and two mergers of fixed-level extrema. It remains
to exclude maxima in the boxes outside the certified families.
The [supporting plane criterion](general/four_analytic.md)
also applies to singular matches at any order.

The [integral response rule](general/README.md) holds near
[every affine resonance](general/jacobi_sign.md) and fails
[at order eight](general/reversal.md). The counterexample has
at least three intersections on one ray. [The high-order proof](general/limit_sign.md)
gives repeated sign changes on the Kerr-attached component.
The [original two moments](general/support.md) can also vanish on
that component. [Adaptive endpoint tests](general/README.md#adaptive-endpoint-tests)
give a new single-derivative criterion and a modified pair of
moments, with [two order-four interval checks](general/equal_switch.md).

For the [single derivative at fixed initial curvature](general/README.md#the-single-derivative-at-fixed-initial-curvature),
the [full angle proof](general/scale_upper.md) establishes strict
positivity on every regular limiting half-line with \(0<K<32/729\).
The [signed count](general/slope_degree.md) now gives exact
zero-or-one multiplicities at prescribed \(g=G(0),S=-G_{xx}(0)\),
with \(K\) free. The [high-order transfer](general/curvature_extremes.md#4-a-single-limiting-inequality-for-uniform-high-order-positivity)
gives the selected derivative sign at every sufficiently high order
uniformly in \(K\). The [extended regional bounds](general/accelerate_band.md)
give the full angular diagram at \(21/512\le K<32/729\) for
\(n\ge10^{5\cdot10^{15}}\). The separate lower interval
\(0<K\le7/16384\) has regular projection for \(n\ge43\cdot10^{18}\).
Its component count and the [intermediate calculation](general/accelerate_band.md#4-a-single-chart-for-the-remaining-search)
remain open.

The proof excludes the required angle of a
[curvature witness](general/bend_normal.md) throughout the jet band.
Separate [negative](general/scale_blocks.md) and [positive](general/scale_shear.md)
blocks bound the absolute normal curvature for all unit tangents.
These results are computer-assisted outside Lean. The general
finite-order question is still open starting at order four.

The exploratory search found **one crossing per order on each of
7,656 rays** at orders 0–5. All eight grid cells flagged for a
stationary angular constant led back to the six known maxima. The
search motivated the test below. Its samples alone cannot exclude
detached components.

The [order-one diagram](positive_orders/README.md) now excludes
detachment at all positive angular levels. For the [positive sign](positive_orders/sections.md)
the last step compares opposite-end variations. The [negative sign](positive_orders/negative.md)
uses a single shot. The [reflection-fixed count](positive_orders/symmetric.md)
also covers orders \(3,5,7,9\) at every positive level. The asymmetric
case at \(5,7,9\) remains open below the respective cutoffs.

At [order two](order_two/README.md) each ordered sign gives a
path-connected locus, with one open arc at each \(0<K<K_2\).
The [intermediate bands](order_two/continuation.md) reach \(1/256\).
At lower levels the central flux selects either the [negative
inward case](order_two/axis.md) or the [positive inward case](order_two/pos_flux.md).
The [first-zero comparison](order_two/pinch.md) closes the last
four subregions. All of this uses free endpoint slope ratio.

At [order three](order_three/README.md), orienting a profile at the
[middle mode zero](order_three/middle.md) and selecting an end by
[central flux](order_three/reversal.md) on the [lower](order_three/lowest.md) and upper bands give one
arc per sign on \(0<K<K_3\). Each signed locus is path connected
and its closure meets Kerr. Throughout \(0<K\le1/128\) the
[flux-selected axis](order_three/flux.md) satisfies \(8K/3<g<32K/3\).
The [final comparison](order_three/next43.md) covers all 43 squares
left below \(1/1024\), allowing a [high sample after the second
zero](order_three/second43after.md) in the last two columns.

## Order-zero proof status

**The [one-end criterion is proved at order zero](../../ORDER_ZERO_CONNECTIVITY.md)**
for every positive angular constant, using analytic bounds and interval
certificates. [Lean checks](../../lean/ZERO_CONE.md) the variation bounds
and panel coverage. The adaptive integrations and global argument remain
outside Lean. At every non-affine match with inward
\(W=G'''/G>0\), at least one of \(UF,VF\) below is nonzero. The
completed fiber for \(0<K<K_0=3267/117649\) is one circle with two
affine marks. Removing them leaves one arc of each sign. Every profile
can approach Kerr at fixed \(K\). No detached order-zero component exists.

For a prescribed ratio of the two inward slopes the complete counting
table holds for [every positive level](zero_strip.md) if the ratio lies
in \([7/25,25/7]\). For unrestricted ratios it holds [from \(K_0/4\)
upwards](slope_counts/local.md) and for [all sufficiently small
positive levels](zero_faces.md), with unknown width near zero.
See also the [rational comparison calculator](zero_ratio.md) and
[Lean proofs of the slope estimates](../../lean/ZERO_SLOPE.md).

| Part of the proof | What is checked |
|---|---|
| [Warp disk](zero_radial.md) and [upper band](zero_band.md) | Both ends pass for \(\operatorname{sd}(G)\le3/98\). This includes every match at \(K\ge99K_0/100\), where the prescribed-slope counts also hold. |
| [Outer region](zero_angular.md) | A fixed-\(K\) derivative works on 23 panels. A [separate exclusion](zero_divided.md) bounds \(w\) on the leftover rectangle. |
| [Narrow region](zero_ridge.md) | The [fixed-slope estimate](zero_slope_cone.md) excludes simultaneous failure even on arbitrarily long returns. A [second form](zero_cone.md) also excludes critical points of \(q\) here. |

The [replay driver](verify_zero.py) checks the certificates and the
parameter cover. Other useful results are [uniqueness at fixed jets](zero_interval_unique.md)
in [eight ranges](zero_interval.md), a [specific tangent near zero](zero_boundary.md)
and the [Jacobi formulation](zero_sturm.md). The proof does not need a
single prescribed directional derivative to have a uniform sign.

## A sufficient condition for the full diagram at a fixed order

Use the [normalized axis data](../../AXIS_PARITY.md) and the completed
order space \(S_n\), which includes precisely the affine resonances of
order \(n\). Change coordinates by
\[
 w=p+D,\quad q=D/w,\quad p=(1-q)w,\quad
 J=2q/(1-q),\quad K=2gq(1-q)w^2 .
\]
Here \(0<g,q<1\), \(w>0\). Use the [analytic divided shot](../../UNIFORM_SHOT.md)
\(F=I(g,p,K)-(n+1)\), so \(S_n\) is given by \(F=0\).
On the positive domain put
\[
 U=g(1-g)\partial_g-\tfrac12(1-g)w\partial_w,\qquad
 V=q(1-q)\partial_q-\tfrac12(1-2q)w\partial_w,
 \qquad (A,B)=-2(UF,VF).
\]
Both fields annihilate \(K\) and their first two coordinates are
independent. Thus \(A=B=0\) is equivalent to dependence of \(dK,dF\).
This includes every singular zero with \(dF=0\). The test works even
at a fold with \(F_w=0\).

Let \(L_n>0\) be a previously established lower bound for an
[upper collar](../../FINITE_PROGRESS.md#2-angular-transitions-and-detachment)
where the completed fibers below resonance are single marked circles.
Here the cutoffs are **inputs** to the continuation argument. At order
zero use \(99K_0/100\) from the [upper band alone](zero_band.md).
At order one use \(5021146473/130516915360\) from the
[earlier upper band](../../ONE_WIDE.md).
Fix \(L_n<T<K_n\).
If \((A,B)\ne(0,0)\) at **all non-affine zeros** with \(0<K<T\),
there is no detached component. Indeed a detached component is closed
in \(S_n\) and has \(K<L_n\). Pick a point on it and restrict to \(K\)
at least the value there. [Fixed-order compactness](../../COMPACTNESS.md)
then gives a maximum. At that maximum either \(dF=0\) or the regular
surface through it lies locally in the component and \(dK\) is normal
to the surface. Both give \(A=B=0\).

### Only one end needs to pass the test

In fact the following weaker condition already gives the entire lower
angular diagram. For every non-affine profile of order \(n\) with
\(0<K<T\), require \((A,B)\ne(0,0)\) **at at least one of its two
ordered presentations**. The successful end can vary with the profile.
There is no derivative test to perform on the affine locus.

To prove this, at a successful end use the implicit function theorem.
The completed order space is locally a smooth surface there, and \(K\)
is a submersion on it. Axis reversal gives the same conclusion at the
opposite end. Indeed the [outgoing jet recovery](../../UNIFORM_SHOT.md)
extends analytically to a neighborhood of a matched shot at each end.
On the solution set these two maps are inverses and preserve \(K\).
The composite is the identity on the first surface patch, so the first
map has injective differential along that patch. Restriction is a local
embedding. Its image exhausts the solution germ at the other end by
continuity of the inverse on solutions. No assertion about inversion
away from matches is needed.

At a resonance below \(T<K_n\), the [local analytic sheet](../../BIFURCATION.md)
has parameters \(t,\epsilon\) with nonzero tilt \(t\). The
[resonance formula and transversality](../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
give \(K_t\ne0\) at \(\epsilon=0\). The initial \(d_0\) is a smooth
nonzero multiple of \(\epsilon\) there. Thus \((K,d_0)\) has invertible
Jacobian on the sheet, including in the initial jet coordinates.
Local completeness identifies this patch with the completed order
space. This proves the submersion assertion there as well.

On every closed positive subband below \(T\), compactness now gives
transport between the fibres by the flow of
\(\nabla_{S_n}K/|\nabla_{S_n}K|^2\). Start inside the known collar.
There is one completed circle at each lower level. The two transverse
resonances split it into two arcs, one of each sign. Each point of
either arc can be joined to Kerr in its closure at that same \(K\).
Together with the collar result this rules out detachment.

**Even orders.** In a common orientation the right value of
\(W=G'''/G\) has sign \((-1)^n\) times the left sign, since its \(n\)
zeros are simple and both endpoint values are nonzero. Inward
orientation introduces one more minus sign at the right, and
normalizing the slope multiplies by a positive number. Hence for
even \(n\), including order zero, one can test only \(W(0)>0\),
equivalently \(d_0<0\). For odd \(n\) both signs remain. One may
instead choose the presentation with smaller \(g\), including ties.

**A scalar target.** Choose a centre \((a,b)\) in the unit square for
each order. It suffices to exclude zeros of
\[
 (g-a)A+(q-b)B=-2\big((g-a)U+(q-b)V\big)F
\]
at one end of every non-affine solution in the indicated band. This
needs just one variational shot per tested presentation. Use
\(\dot g=g(1-g)(g-a)\), \(\dot q=q(1-q)(q-b)\) and
\(\dot w=-w((1-g)(g-a)+(1-2q)(q-b))/2\).
If the scalar test holds at **every** presentation on a completed
fibre, including at the resonances, it gives a stronger conclusion.
Indeed, at fixed \(K\) eliminate \(w\). Every nonconstant trajectory
in the square tends to the centre backward and to the boundary forward.
A compact fibre transverse to this flow misses the centre. Choose a
small circle about the centre inside the square and closer to the centre
than every fibre point. Projection along the flow to this circle is a
local diffeomorphism on each fibre component, since distance increases
strictly on every trajectory. By compactness it is a finite covering.
The different intersections on one trajectory are ordered by travel time
from the small circle, so the sheets cannot permute. Each connected
component therefore crosses every trajectory exactly once.

## What the search checks

The [previous census](../census.md) fixed \(K,g\). Here we fix \(g,q\)
and sweep \(w\). This tests the [parity prediction](../../AXIS_PARITY.md)
that a nonisolated slice of a detached component at fixed \(g\) forces
at least three roots on an open interval of \(q\). We also search for
stationarity on the detected solutions. Where \(F_w\ne0\), implicit
differentiation gives
\[
 (u,v)=\frac{(A,B)}{w F_w}
   =\frac{\partial\log K}{\partial(\operatorname{logit}g,\operatorname{logit}q)} .
\]
We monitor the radial margin \(M\) and the signed transversality \(P\)
\[
 M=-\frac{(g-a)u+(q-b)v}{(g-a)^2+(q-b)^2},\qquad
 P=\frac{wF_w}{g(1-g)|F_g|+q(1-q)|F_q|+w|F_w|}.
\]
The centres in [search.py](search.py) approximate the known maxima
and were chosen using pilot runs. They affect only the margin.
The table gives **sample minima**, with \(P\) using the orientation
of the numerical angle.

| Order | Minimum \(M\) | Minimum \(P\) | Candidate cells | Stationary \(K\) |
|---|---:|---:|---:|---:|
| 0 | 1.552041 | 0.381764 | 1 | 0.027769041811 |
| 1 | 1.147941 | 0.381394 | 1 | 0.038491635136 |
| 2 | 0.872954 | 0.381130 | 1 | 0.041607871738 |
| 3 | 0.724256 | 0.381081 | 1 | 0.042765680382 |
| 4 | 0.613714 | 0.381070 | 3 | 0.043272972107 |
| 5 | 0.552830 | 0.381068 | 1 | 0.043524365233 |

* Each coordinate uses \(i/80\) for \(i=1,\ldots,79\), supplemented
  by \(2^{-j},1-2^{-j}\) for \(7\le j\le10\). Include \(q=2/3\)
  as well. The maximum spacing is \(1/80\).
* The upper limit \(W\) for \(w\) is the minimum from the
  [axis bounds](../census.md) \(g/2+3p/16+D/48\le1,\ g^2p\le1/8\)
  and \(K\le32/729\). Use 384 linear and 384 logarithmic subdivisions
  down to \(2^{-24}W\), plus geometric refinement around zero initial
  slope and zero amplitude. Scan for every nodal rank change with
  rank capped at six. The second run halves the subdivision counts.
* [rays.cpp](rays.cpp) reuses the [census integrator](../census.cpp).
  Rank probes use binary64. After bisection, polish the matches in
  two-double arithmetic. Take the tangent of the divided angle mismatch
  as the numerical local residual. Differentiate both endpoint series
  and the Taylor flow with forward derivatives at fixed step lengths.
  Include the outgoing section time correction \(\delta s=-\delta r/r_s\)
  before the right endpoint inversion. The two runs use degree 26
  and 28 with outgoing sections at \(r=-10,-12\), respectively.
  Both start at \(r=16\). These are numerical approximations, with
  different cuts from the rigorous analytic construction.
* In each of 7,482 cells per order, flag a candidate if the four
  corners bracket zero in each of \(u,v\) separately. Start Newton
  at each flagged centre. Use finite differences of the derivatives
  for its Jacobian and compare the derivatives to finite differences
  of \(\log K\) at the Newton iterates. Three starts at order four
  converge to the same point.

## Replay and limitations

Run from the problem root with Python 3 and a C++17 compiler.

~~~
python3 -B research/detached/search.py --jobs 8
~~~

Add `--raw /path/to/empty/directory` to retain the CSV files.
The [recorded replay](replay.txt) used 6,052,374 and 3,118,961 rank
probes. Both runs found 45,936 roots with no rank reversals or failed
brackets. Across cuts the largest relative \(K\) difference was
\(2.3\cdot10^{-16}\) or less at binary64 output precision. The
largest absolute difference in a logit derivative was below
\(1.8\cdot10^{-15}\). The two-ended midpoint state discrepancies
in the sum norm reached \(4.29\cdot10^{-8}\) and \(2.94\cdot10^{-10}\),
respectively. Shared code and truncation errors limit the comparison.

Pairs of crossings between probes, tangencies, singular solutions,
unsampled boundary regions and stationary points invisible at cell
corners can all escape detection. Newton convergence gives no cell
exclusion. The scalar condition above remains unproved in general.
The [order-zero proof](../../ORDER_ZERO_CONNECTIVITY.md) uses the
weaker pair of derivatives and separate interval calculations covering
every possible solution, including those outside the sampled graphs.
