# General connectivity of the negative-Λ solutions

**Status on 16 December 2026.** For every sufficiently high
order, each sign has exactly one connected non-affine component
with the axes ordered. Both closures meet Kerr. The
[all-angle proof](FULL_PROJECTION.md) also gives the complete
angular transition table at these orders. The cutoff in order
is unknown over the whole interval. The
[regional cutoff](research/detached/general/effective_band.md)
\(n\ge10^{5\cdot10^{15}}\) suffices for the entire diagram on
\(7/160\le K<32/729\). The proofs below also give signed connectivity at
orders **zero through three** for every positive angular level where
the sign occurs. Only finitely many detached components are possible
in total. The first order where one could occur is four.

The [universal integral sign](research/detached/general/README.md)
fails. A [certified order-eight example](research/detached/general/reversal.md)
has three or more solutions on one fixed \(g,D/p\) ray and a
strictly reversed sign on a middle crossing. [High-order reversals](research/detached/general/limit_sign.md)
occur on the Kerr-attached family itself. A positive integral
representation holds locally [near every admissible affine resonance](research/detached/general/jacobi_sign.md).
The [original two moments](research/detached/general/support.md)
also vanish at strict local maxima on attached profiles. The
[adaptive endpoint analysis](research/detached/general/README.md#adaptive-endpoint-tests)
proves the larger-slope sign rule throughout an upper angular
strip of unknown width. A [single derivative at fixed warp and second derivative](research/detached/general/equal_switch.md)
would suffice for connectivity with a different endpoint choice.
The [modified moment test](research/detached/general/moment_obstruction.md)
works at sufficiently high orders on each compact interior angular
band, with [a unique switch and two peaks](research/detached/general/selected_shape.md)
per sign there. The general finite-order exclusions remain open.
The [uniform phase estimate](research/detached/general/phase.md)
also bounds the phase error independently of order and angular
constant on the central interval.

For the fixed-curvature derivative,
[the continuous angle proof](research/detached/general/scale_upper.md)
gives strict positivity on all regular limiting half-lines.
The [signed count](research/detached/general/slope_degree.md)
is the exact zero-or-one count with \(G(0),G_{xx}(0)\) prescribed
and \(K\) free. The [transfer theorem](research/detached/general/curvature_extremes.md#4-a-single-limiting-inequality-for-uniform-high-order-positivity)
gives the selected derivative sign for all sufficiently high orders
with one nonexplicit cutoff. This gives another proof of eventual
signed connectivity. The new limiting theorem and interval
computations are outside Lean.

The [second finite-order search](research/detached/README.md) varies
the angular constant along rays of fixed \(g,D/(p+D)\). A single
directional derivative on a level of \(K\) gives a sufficient
exclusion test even where the ray projection folds. The [one-end argument](research/detached/README.md#only-one-end-needs-to-pass-the-test)
reduces the required check to one presentation of each non-affine
solution. At even orders only one sign needs testing. The scan found
one crossing per order 0–5 on 7,656 rays and no additional stationary
point. Sampling does not prove the required derivative bound.

**At order zero the [one-end criterion holds throughout the positive angular range](ORDER_ZERO_CONNECTIVITY.md).**
With \(K_0=3267/117649\), every \(0<K<K_0\) gives one completed
circle. The two affine marks split it into an open arc of each sign,
each approaching Kerr at that same \(K\). Only the homogeneous mark
remains at \(K_0\). No order-zero component is detached. The
computer-assisted proof combines a [radial estimate](research/detached/zero_radial.md),
an [interval cover](research/detached/zero_angular.md) and a
[fixed-slope variation](research/detached/zero_slope_cone.md) on the
[last narrow region](research/detached/zero_ridge.md).
The [Lean replay](lean/ZERO_CONE.md) covers several analytic estimates
and the panel cover. The adaptive integrations and global proof remain
outside Lean.

**At order one the [full angular diagram](research/detached/positive_orders/README.md)
excludes detachment for both signs.** At every \(0<K<K_1\)
there is exactly one open arc of each sign. For the [negative
sign](research/detached/positive_orders/negative.md) one selects
an axis by flux. The [positive-sign proof](research/detached/positive_orders/sections.md)
compares a single variation from both axes across an interval
of unrestricted length. These calculations are outside Lean.
The [choice of initial axis](research/detached/positive_orders/axis_warp.md)
gives a warp strictly below \(7/8\) at one end at every order.
The bound improves to \(3/4\) below.
At \(n=3,5,7,9\) the [reflection-fixed count](research/detached/positive_orders/symmetric.md)
excludes a detached component containing any reflection-fixed profile
at any positive level. A component could still be exchanged with another
component by reflection or be invariant without a fixed point.

**The [order-two result](research/detached/order_two/README.md)
excludes detachment at every positive level.** For each \(0<K<K_2\)
the two affine marks divide the completed circle into one arc of
each sign. Below the [two intermediate bands](research/detached/order_two/continuation.md)
the central flux selects an end. The [negative inward case](research/detached/order_two/axis.md)
uses two supplements to cover its last 66 squares. In the [positive
inward case](research/detached/order_two/pos_flux.md) the [first-zero
comparison](research/detached/order_two/pinch.md) settles the four
remaining subregions. Transport on compact positive bands then gives
path connectivity for each ordered sign with free endpoint slope ratio.

**At [order three](research/detached/order_three/README.md) there are no detached components.**
There is one arc of each sign for \(0<K<K_3\). Here the
inward signs at the two axes agree. In the [middle-zero calculation](research/detached/order_three/middle.md)
the sign of \(Q_x\) at the second mode zero selects the axis for
the one-end test. On the [lower band](research/detached/order_three/lowest.md)
and near resonance a [flux test](research/detached/order_three/reversal.md)
selects the axis. The latter choice gives \(g<3/4\) and
[\(g^2<2^{30}K\)](research/detached/order_three/reversal_jets.md)
at every non-affine order. At order three on \(0<K\le1/128\) the
[new bounds](research/detached/order_three/flux.md) give \(8K/3<g<32K/3\)
and \(g<9/128\) in this orientation. The [last 43 squares](research/detached/order_three/next43.md)
touch \(g=0\). For the last two columns it suffices to treat
the negative sign. A [second-node comparison](research/detached/order_three/second43.md)
and a [later high sample](research/detached/order_three/second43after.md)
allow this comparison all the way to arbitrarily small positive \(K\).
The order-three angular proof is outside Lean.

The [finite-order results](FINITE_PROGRESS.md) exclude detachment
in explicit upper angular intervals at every order, including
[order zero](ORDER_ZERO_CONNECTIVITY.md), [order one](research/detached/positive_orders/README.md) and
[order two](research/detached/order_two/README.md), [order three](research/detached/order_three/README.md) and [orders four and six](EVEN_DISK.md).
Both counting tables now apply at every order at least for
\(K\ge K_n\exp(-10^{-5}b_n^2)\) by the [wider finite intervals](FINITE_WIDE.md)
and [high-order slope argument](OVERLAP_SLOPE.md). The
[affine comparison](EFFECTIVE_AFFINE.md) also gives an explicit
attachment test for arbitrary tilt at every positive \(K\), keeping
\(K\) fixed below resonance. The [axis estimates](EFFECTIVE_AXIS.md)
bound the error in the squared oval equation near the upper endpoint.
The [upper endpoint proof](research/detached/general/effective_top.md)
gives the angular diagram and excludes detachment throughout
\(0<\sqrt{3m-1}\le\exp(-10^{16})\) at every order, where \(m\)
is the upper homogeneous root. The
[finite comparison](research/detached/general/effective_shadow.md)
controls the errors in transferring a successful cone test once
\(n(3m-1)\ge10^6(2.1\cdot10^{13}+2100\log\mathcal M)\) with
\(\mathcal M=10^{220}(3m-1)^{-5}\). The
[two corridors](research/detached/general/effective_corridor.md)
and [direct angular calculation](research/detached/general/effective_band.md#2-the-direct-angular-calculation)
supply these tests through \(K=7/160\). At \(n\ge4\cdot10^{21}\)
the projection is already regular on
\(7/160\le K\le.04388928436\). Counting the fibers uses a higher
order bound to reach an interval of known counts.

For lower angular levels the [vertex exclusion](FINITE_VERTICES.md)
and [finite raw bounds](research/detached/general/effective_zero.md)
give a compact search in three charts. The
[termination proof](research/detached/general/effective_search.md)
includes the \(K=0\) faces and uses fixed-level transversality.
The [depth-four trial](research/detached/general/effective_enclosures.md#4-replay-and-limits)
left 8,990 leaves unresolved. No all-angle numerical cutoff follows
from this trial.

At order zero the [variance estimate](ZERO_BLOCKS.md) excludes
detachment whenever \(\operatorname{sd}(G)\le3/98\). In particular
\(\max G-\min G\le.0734\) suffices at every slope. Orienting so
\(W>0\), this extends to .0805 when \(k_L\ge k_R\).

The [fixed-warp argument](AXIS_PARITY.md) gives an attached
member at every completed order and every prescribed
\(0<g<1,\ J=K/(gp^2)>0\). For each fixed order this member is
unique if \(g\) is sufficiently close to one. At such \(g\)
the positive angular counts are two, one and zero across a single
maximum. Section 5 there extends the cubic obstruction to
noncompact detached components. The [local graph calculations](ANGULAR_SECTIONS.md)
prove regularity around ten examples at orders zero through three.

The [order-one comparison](ONE_COMPARISON.md)
closes the final case of the odd maximum theorem. The
[variance tests at all orders](ALL_ATTACHMENT.md) give a path to
Kerr at fixed difference of inward slopes whenever the standard
deviation of the warp is below an explicit threshold. These tests
apply to individual profiles at any positive angular level, even
without a compactness hypothesis.

The [warp crossing theorem](WARP_CROSSING.md) and
[curvature and slope tests](CURVATURE_COMPARISON.md) restrict
candidate profiles and variations on any compact detached component.
The [quantitative passage](EFFECTIVE_BAND.md) and
[interior limit](EFFECTIVE_CORE.md) apply over the entire angular
range. A [scaled estimate](SCALED_CORE.md) improves the control
when \(n\sqrt{3m-1}\ge10^{14}\) for the upper homogeneous root \(m\).
The [transfer estimates](EFFECTIVE_TRANSFER.md) give strict phase
derivatives and a nonsingular match on the interior segment.
The [outgoing axis estimates](EFFECTIVE_ENDS.md) and
[slope argument](STRIP_ATTACHMENT.md) exclude detached profiles
for a growing interval of log slope ratios at each fixed \(K\).
The [incoming match](EFFECTIVE_INCOMING.md) shows that in the
same regime a detached profile must have
\(|G'''/G|>\exp(3.1n\sqrt{3m-1})\) at the smaller-slope axis
in the unit interval. The extreme ratios with very large endpoint
derivatives and the regime of smaller \(n\sqrt{3m-1}\) are only
partly covered outside the effective upper strip.
The [overlap bound](THRESHOLD_OVERLAP.md) for neighboring orders
does not give the all-angle cutoff.

Fix the order \(n\) and the sign of \(W(0)=G^{(3)}(0)/G(0)\) at
the left axis. At any order there is exactly one component
reaching Kerr. A further component would be detached if its
closure missed Kerr as \(K\) varies. A disconnected fiber at
one value of \(K\) does not establish detachment.

At every \(0<K<32/729\) and every \(c\ne0\) there is exactly
one simple limiting shot. The [projected discriminant](D_TURNS.md)
vanishes for both signs throughout the angular range. Uniform
matching on compact bands and the two endpoint theorems then
give the high-order result. [Lean verifies several steps](LEAN_PROJECTION.md)
under explicit hypotheses. The estimates and the global topological
argument still rely on written and computer-assisted proofs.

At every order a uniform neighborhood of the affine profiles
belongs to the component reaching Kerr. Section 3 gives the
precise norm and a second test using the slopes, order and
angular constant. The following finite-order results concern
the part of the question left open by the high-order proof.

## 1. Which low orders are settled near zero?

There is **one common \(\delta>0\)** for the following twelve
rows. At each \(0<K<\delta\) the complete order space with
its two resonances adjoined is one circle. Removing the
resonances leaves one open interval of each sign. Each interval
therefore reaches Kerr at both ends. The projection to \(K\)
is regular in this strip. The proof does not supply a numerical
value of \(\delta\).

| Order | Reflection on the signed intervals | Proof |
|---|---|---|
| 0 | Exchanges them | [Earlier count](SMALL_K_COUNTS.md) |
| 1 | One fixed point in each | [Earlier completion](CONNECTED_SHOTS.md) |
| 2 | Exchanges them | [New order-two proof](CC_ORDER_TWO.md) |
| 3 | One fixed point in each | [New negative](CC_ORDER_THREE.md) and [positive](CC_ORDER_THREE_POSITIVE.md) proofs |
| 4 | Exchanges them | [Weighted phase and orientation proof](CC_ORDER_FOUR.md) |
| 5 | One fixed point in each | [Sheared initial jets](CC_ORDER_FIVE.md) |
| 6 | Exchanges them | [Corrected Prüfer angle](CC_ORDER_SIX.md) |
| 7 | One fixed point in each | [Twelve zeros](CC_TWELVE_ZEROS.md) |
| 8 | Exchanges them | [Twelve zeros](CC_TWELVE_ZEROS.md) |
| 9 | One fixed point in each | [Twelve zeros](CC_TWELVE_ZEROS.md) |
| 10 | Exchanges them | [Twelve zeros](CC_TWELVE_ZEROS.md) |
| 11 | One fixed point in each | [Twelve derivative zeros](CC_ORDER_ELEVEN.md) |

For each of these orders a detached component would therefore
have to be **compact** in the positive non-affine locus. At
orders zero through three the full angular proofs above exclude those
compact components as well.

The lower end leads to the C–C boundary problem at
\(K=0\), where \(Q,G,P\) all vanish simply at both axes.
Its endpoint parameters are the positive ratios
\(\lambda_i=(P/G)_i\). The following arguments give the low-order results.

* The [second interval proof](CC_SECOND_EDGE.md) gives exactly
  one transverse C–C match at each \(\lambda_L\ge4\) for every
  \(n\ge2\). The [first interval](CONNECTED_SHOTS.md) already
  covered \(0<\lambda_L\le1/4\). Reflection applies both tests
  to the other endpoint. A compact C–C component or a
  nontransverse match must have **both** values strictly between
  \(1/4\) and \(4\).
* At order two and for the negative sign at order three, bounds
  on \(L=P/G\), ordering of extrema and finite Sturm comparison
  rule out the whole remaining rectangle.
* For the positive sign at order three, a first choice of orientation
  gives a uniform bound \(L\ge1/8\). A second orientation gives a
  regular shooting coordinate at the endpoint with smaller
  \(\lambda\). The smaller of the two values cannot have a local
  minimum on the matched curve, excluding every compact component.
* At all orders in the earlier rectangle the
  [middle rectangle bounds](CC_MIDDLE_BOUNDS.md) give \(1/8\le L\le4\) and \(G\le15/16\) throughout the match.
  At order four the two inward signs are opposite. The
  [new proof](CC_ORDER_FOUR.md) tracks the oscillation phase and
  shows that whichever endpoint realizes
  \(\min(\lambda_+,1/\lambda_-)\) gives a regular local coordinate.
  This function increases strictly to a unique maximum
  and then decreases strictly. Every intermediate value
  occurs exactly twice.
* [Order five](CC_ORDER_FIVE.md) uses the same oscillation
  estimate with a different choice of coordinates on the initial
  data. This gives the two-to-one count below a unique symmetric
  maximum of \(f=\min_i\min(\lambda_i,1/\lambda_i)\) for each sign.
* [Order six](CC_ORDER_SIX.md) uses the all-order cutoff below,
  then a corrected angle to control the remaining shots from
  the negative endpoint. Reflection covers the other orientation.
  The coordinate \(1/\lambda_-\) is injective in the remaining
  region.
* [Orders seven through ten](CC_TWELVE_ZEROS.md) use one
  interior point defined independently of orientation. In the
  last rectangle of the energy proof, six zeros of \(L-1\)
  must occur strictly before that point from each end.
  Interlacing forces order at least eleven, excluding the
  rectangle for all four orders.
* [Order eleven](CC_ORDER_ELEVEN.md) uses a longer radial
  interval and counts six zeros of \(H=(\log L)_t\) on each
  side of the same point. This excludes the smaller rectangle
  at every order below twelve.

**All orders.** The [minimizing-endpoint proof](CC_MINIMUM.md),
[additional sectors](CC_MINIMUM_EXTENSION.md),
[energy calculation](CC_ENERGY.md) and
[final radial extension](CC_ORDER_ELEVEN.md#1-the-new-radial-interval)
narrow the unresolved rectangle to
\[
                  511/512<\lambda_L,\lambda_R<512/511 .
\]
A compact C–C component, a nontransverse C–C match or a C–C
limit of detached profiles at a fixed order would have to be
in this rectangle. There the angular energy is below \(1/160\)
and \(Q\) has precisely three simple critical points. At each
fixed order [the oscillation bound](CC_ENERGY.md#3-an-explicit-distance-from-the-affine-corner-at-fixed-order)
also gives an explicit distance from \(f=1\).

The proof certifies the derivative at an endpoint attaining
\(f\) for \(f\le511/512\), and a decreasing path leads to a known
outer chart. At all orders each prescribed \(0<f\le511/512\)
strictly below the maximum on the two-ended component occurs
[exactly twice](CC_MINIMUM.md#counts-in-the-region-covered-at-every-order).
Separately, at all sufficiently high orders the
[balanced-endpoint proof](CC_BALANCED.md) gives exactly one
tie of the endpoint functions, a unique maximum of \(f\),
and exactly two profiles per intermediate \(f\) on each
signed C–C line. The order cutoff is unknown.

In the settled cases each allowed signed C–C locus is a smooth line. Continuing compact
segments toward their known ends attaches nearby positive solutions.
The proofs use the earlier compactness and other boundary charts
to exhaust the full positive fibers. The limiting problem alone
does not give that conclusion.

## 2. One count covering all orders

Shoot from a regular left axis with normalized unit slope. Retain
only initial triples \((G(0),P(0),K)\) whose right endpoint is a
**singular simple cap**. Call this open set \(\mathcal V\).
It contains no regular two-axis solutions. The
[nodal-domain theorem](NODAL_DOMAINS.md) proves that, for
every sufficiently small \(k>0\), the total count of detached
components is
\[
             \dim H_2(\mathcal V_{\ge k},\mathcal V_k;\mathbb Q).
\]
The two signs can be counted separately. Compact detached
components are counted by \(b_2(\mathcal V)\). The ones
reaching \(K=0\) in the limit are counted by the kernel of
\(H_1(\mathcal V_k)\to H_1(\mathcal V_{\ge k})\).
The [all-angle theorem](FULL_PROJECTION.md#4-angular-transitions-and-the-finite-remainder)
and [fixed-order finiteness](ADS_PASSAGE.md) now imply that
**both ranks are finite**. Only orders below the unknown
connectivity cutoff can contribute. By §1 any noncompact
detached component has order at least twelve.

There is a separate formula (8) in the nodal-domain proof for
each sign and order. It remains valid at singular matching
points. The growth coefficient in §5 there vanishes, and so
do all sufficiently late individual ranks. The total rank
has yet to be computed.

[The interval checker](nodal_shoot.py) certifies open conditions
from finite integrations, including a uniform rule for stopping
before the second cap. A grid of cubes with every exposed face
certified off the order in question and an interior point on
the opposite side from one face proves compact detachment.
Every compact component with even one simple matching point admits
such a finite test in principle. The tests run here check
the method on small boxes. They do not perform an exhaustive
search or exhibit a detached component.

## 3. How far a detached component must get from Kerr

Use a unit interval. Let \(k_L,k_R\) be the inward slopes and
\(\kappa=\min(k_L,k_R)\). The affine profile with these slopes is
\(G_0=m+a(2x-1)\), with \(m=(2-k_L-k_R)/6,\ a=(k_L-k_R)/2\).
Its angular constant is
\(K_0=8m(m^2-a^2)(1-2m)((1-m)^2-a^2)\).

**There are constants \(c_0,c_1>0\) independent of order and
angular constant** such that every point on a detached component
would have to satisfy both inequalities
\[
     \inf_{l\ {\rm affine}}\|G-l\|_\infty\ge c_0,\qquad
            1-K/K_0\ \ge c_1(n+1)\kappa .
\]
This includes components with a limit at zero angular constant.
The [proof and the high-order estimates](ANGULAR_GAP.md) use
[control of both endpoints down to zero](INTERIOR_ENDS.md)
and [separation in the regular shooting coordinates](INTERIOR_SEPARATION.md).
The proof supplies no numerical value of either constant.

The [uniform separation corollary](FULL_PROJECTION.md#uniform-separation-at-all-orders)
strengthens these tests. On every detached component both
\(1-K/K_0\) and the **mean absolute distance to every affine
function** have a positive lower bound independent of \(n,K\).
So do both slopes and both endpoint magnitudes of \(W\).
This uses finiteness of the possible orders and yields no
numerical lower bound.

### A count at fixed angular gap

Let \(N=n+1\), let \(m_+\) be the root in \((1/3,1/2)\) of
\(K=8m_+^3(1-m_+)^2(1-2m_+)\), and put
\[
 \gamma=\sqrt{3m_+-1},\qquad \omega=\sqrt{25-35m_+}/2,\qquad
 d=\pi\gamma/\omega,\quad E=N e^{-Nd},\quad
 g=1-K/K_0,\quad r=\log(k_R/k_L).
\]
For sufficiently high orders on any compact interior angular
band, the table summarizes the counts at fixed \(K,n\), ordered
axes and one specified sign. Here \(0<b<B\) depend on the
band and \(g_{\max}\) may depend on the sign.

| Prescribed gap | Number of profiles of this sign |
|---|---:|
| \(0<g\le bE\) | 2, one near each Kerr resonance |
| \(bE<g<BE\) | Varies. Many profiles can belong to a single component |
| \(BE\le g<g_{\max}\) | 2, on the attached arc |
| \(g=g_{\max}\) | 1, a nondegenerate maximum |
| \(g>g_{\max}\) | 0 |

The [small-gap proof](SMALL_ANGULAR_GAP.md) gives the first row.
The [slope sum proof](SLOPE_SUM.md) gives the last three. The
maximum occurs at \(r=O(E)\), exactly zero for odd orders.
This maximum is of the **gap at a given \(K\)**. The question
of the largest possible \(K\) at an order is separate.

The [oscillation theorem](GAP_OSCILLATIONS.md) explains the
middle range. At fixed \(K\) there is a nonempty open interval
of constants \(y\) for which \(g=yE\) has
\((2/d)\log N+O(1)\) hits per sign on a single attached arc.
They come from oscillations in \(Nd-|r|\) over a range of
length \(\log N+O(1)\) at each end. In fact
\[
 \max_{g>0}\#\{\text{profiles at this gap of this sign}\}
                         =\frac{2}{d(K)}\log N+O(1)
\]
uniformly on compact interior angular bands. The
[extreme-ratio bound](GAP_UNIFORM.md) and its
[extension to varying levels](GAP_OSCILLATIONS.md#uniformity-of-the-maximum-over-compact-bands)
bound the number of hits in the extreme regions even at
exceptional targets. The [finite test](GAP_EXTREMES.md) gives
eventual counts there at fixed \(K\) outside finitely many
normalized gap values. The integer rule in §4 of the oscillation
theorem has further exceptions. The all-angle connectivity
result does not count profiles at every prescribed gap.

A [bound for additional circles](CIRCLE_BOUND.md) turns this
calculation into a connectivity test. At a fixed angular level
add the local discriminant orders \(B_\xi\) on the limiting
stable locus for one sign at the positive extreme. With a
suitable cut, \(2m_\xi+1\le B_\xi\), where \(m_\xi\) counts
additional circles. Every extra circle has at least two stationary points,
and the known interval has at least one. The proof gives a
formula using just discriminants and resultants of the
limiting equation, and subtracts further known turns.
The different projection below avoids evaluating this sum.

There is also a separate [balance theorem](ENDPOINT_BALANCE.md)
for \(w_L=k_L^3|W(0)|,\ w_R=k_R^3|W(1)|\). At each \(K\)
on the band and high enough order, each sign has exactly one
profile with \(w_L=w_R\). The proof gives counts at every
sufficiently small prescribed value of \(\sqrt{w_L^2+w_R^2}\).

These bounds previously confined possible high-order
detachment to the extreme regions. The all-angle proof
excludes it there too.
The [leading coefficient](GAP_COEFFICIENT.md) gives
\(g/\|G-G_0\|_2^2=15/m_+^2+O(1/N)\) in either extreme,
including along non-affine profiles tending to a resonance.

### Evaluation of the discriminant

The [double-end calculation](D_TURNS.md) proves that the original
sum increases by exactly two per full period per sign for sufficiently
deep cuts at a fixed regular phase. This explains why a large value
alone cannot detect an extra component. The same calculation uses a
second projection \(J\) with no turns near either limiting endpoint.
Its sum is an even integer \(B^J_\xi(K)\ge2m_\xi(K)\) independent
of the cut. It vanishes if and only if the oriented derivative
in [equation (5)](D_TURNS.md#3-an-uncut-discriminant-and-its-parity)
is negative at every accessible nonconstant stable shot of that sign.

The [all-angle evaluation](FULL_PROJECTION.md#1-exhaustion-of-the-limiting-section)
proves the stronger strict derivative test at **every** nonconstant
stable shot. Hence \(B^J_\pm(K)=m_\pm(K)=0\) throughout the
open angular interval.

### What remains at intermediate angles

No region of the limiting projection remains untreated. The
[two-sign separation](DOUBLE_WEDGE.md#2-separating-the-two-signs)
left \(K<3/8192,\ m>639/1280,\ 2t_D<t<2^{-13}\) with very
different jets on the two signs. The final steps were as follows.

| Case | Exclusion |
|---|---|
| \(c>0\) | [Large initial \(P_i\) and a bounded variation](PLUS_FLOW.md) |
| \(c<0,\ g<1/8,\ \max(g,P_i)\ge1/1024\) | [Three grids](G_PANEL.md), including \(8<(P_i+D_0)/g<16\) for \(1/16\le g<1/8\) |
| \(c<0,\ g,P_i\le1/1024\) | [Scalar bounds](D_END_LOCAL.md) and [small-jet transport](D_END.md) |
| \(c<0,\ g\ge1/8\) | [Localization](G_VERTEX.md) and [two cones with a long-interval estimate](G_END.md) |

Here \(D_0=K/(2gP_i)\), \(t=g^2P_i/(2m^3(1-m))\) and
\(t_D=(1-2m)^2(1-m)/(2m^3)\). This leaves a finite-order
problem. The [uniform argument](FULL_PROJECTION.md#3-uniformity-in-angular-constant)
rules out any sequence of extra angular critical points with
orders tending to infinity. It supplies no numerical order at
which it becomes valid. It does not eliminate critical points
at lower orders or determine their signed fibers.

<details>
<summary>Earlier angular bounds and how the covers fit together</summary>

The following records the proof before the last four exclusions.
A uniform circle with two marked resonances on an upper strip is
always restricted to \(K<K_n\). For \(K\ge K_n\) use the
[cap cases](FULL_PROJECTION.md#4-angular-transitions-and-the-finite-remainder).

The [directional test](PROJECTED_STRIP.md) certified zero for both
signs for \(K_e\le K<32/729\), where \(K_e\) is the exact value at
\(\gamma=81/1024\). The [strip theorem](EXTENDED_STRIP.md)
excludes detached profiles there at every sufficiently high order.
This increased the previous explicit strip width by a factor of
about \(2.57\). The resulting strip occupied about \(0.01472\%\)
of the full \(K\) range. The comparison \(K_{19}<K_e<K_{20}\)
does not give an order cutoff.

The [extended calculation](ALL_CONE.md#7-a-larger-strip-with-no-projected-critical-points) treats the adjacent
closed strip \(81/1024\le d=\sqrt{3m-1}\le361/4096\).
Writing \(k(m)=8m^3(1-m)^2(1-2m)\), the new lower endpoint
is \(K_b=k((1+(361/4096)^2)/3)\approx0.04388577981877\).
Together the tests give both projected counts zero on
\(K_b\le K<32/729\). This is \(0.02271\%\) of the angular interval,
a factor of \(1.5422\) in width over the result at \(K_e\).
On the added compact band \([K_b,K_e]\) the nonzero projected
derivative excludes a vanishing stable gradient away from \(A\),
and the homogeneous test handles \(A\). The same
[uniform matching argument](TUBE.md#6-from-the-derivative-to-connectivity)
therefore gives one completed circle and one open interval per sign
after deleting the resonances, for all sufficiently high orders.
Taking the larger of the two existential cutoffs combines this
with the previous upper strip.

The [next strip](NEXT_STRIP.md) adds \(361/4096\le d\le441/4096\).
Put \(K_c=k((1+(441/4096)^2)/3)=0.04387351059185859\ldots\).
The same argument applies on \([K_c,K_b]\), so both projected
counts vanish and the uniform high-order conclusion holds on
\(K_c\le K<32/729\). This is about \(0.05066\%\) of the full range,
a factor of \(2.23088\ldots\) in width over the result at \(K_b\).

The [tapered strip](TAPERED_STRIP.md) adds
\(441/4096\le d\le2401/16384\). Define
\[
 K_{\rm tap}=k\big((1+(2401/16384)^2)/3\big)=0.043819090291908704\ldots .
\]
Again both counts vanish on this closed band and the same compact
matching argument applies. Taking the larger of the two order
cutoffs gives the uniform high-order conclusion throughout
\(K_{\rm tap}\le K<32/729\). The width is now about \(0.17463\%\)
of the full angular range.

The [next extension](SIX_STRIP.md) treats
\(2401/16384\le d\le169/1024\). Put
\[
 K_6=k\big((1+(169/1024)^2)/3\big)=0.0437721262148916249\ldots .
\]
The new band is compact and both counts vanish there. Taking the
larger of its high-order cutoff and the preceding cutoff gives the
uniform conclusion on \(K_6\le K<32/729\). This covers about
\(0.281625\%\) of the angular interval.

The [tilted volume calculation](TILTED_STRIP.md) reaches \(m=17/48\)
and the [volume floor](VOLUME_FLOOR.md) reaches \(m=23/64\).
The [eighth band](EIGHTH_FLOW.md) gives both counts zero
through \(m=53/128\). In particular
\[
 K_8=k(53/128)\approx0.03351220357,\qquad K_8\le K<32/729
\]
covers \(23.655\%\) of the full \(K\) interval. The width has
increased by a factor of about 83.99 from the strip at \(K_6\).

The [tilted volume proof](NINTH_FLOW.md) closes the ten remaining
boxes through \(9z\), extends the global exclusion through \(10z\)
and joins the separate band around \(7/16\) to the upper strip.
The [previous extension](ELEVENTH_FLOW.md) reached \(m=119/256\).
The [double-end ratio proof](RATIO_FLOW.md) reached
\(K_{14}=k(125/256)\approx0.00571576120\).
The [new combined proof](DOUBLE_WEDGE.md) now gives
\[
 K_*=3/8192=0.0003662109375,\qquad K_*\le K<32/729 .
\]
This interval occupies \(99.166\%\) of the whole \(K\) range.
At each such \(K\), every signed direction \(c\ne0\) has exactly
one simple limiting shot. The compact-band matching argument gives
one completed circle and one interval per sign after removing the
Kerr resonances, uniformly at sufficiently high orders for
\(K<K_n\) in this strip.

**The former intermediate region.**

Put \(z=3m-1,\ t=g^2P_i/(2m^3(1-m)),\ V=-\log t\) and
\(c=\log(\widehat g/g)/V\) as in [the all-angle calculation](UNIFORM_FLOW.md).
Let \(D_0=K/(2gP_i)\). Every stationary point of the projected
stable test, including those on a component missed by continuation
from Kerr, must satisfy
\[
 \boxed{\begin{gathered}
    K_s<K<3/8192,\quad m>639/1280,\quad 2t_D<t<2^{-13},\\
    18z<V<\log(1/(2t_D)),\quad -171/512<c<1/4,\quad |c|>c_0,\\
    g+P_i>2^{-24},\qquad g+D_0>2^{-24}.
 \end{gathered}}
\]
Here \(c_0,K_s\) are positive without certified numerical values.
The [vertex proof](VERTEX_FLOW.md) gives the last line. The
[two signs](DOUBLE_WEDGE.md#2-separating-the-two-signs) require
different jets.

| Direction | Additional necessary conditions |
|---|---|
| Negative | \(K<1/8192,\ t<2^{-20},\ V>27z,\ P_i<3/64,\ cV<-\log2\) |
| Positive | \(t>5.68t_D,\ P_i>2/9,\ D_0<1/16,\ cV>1\) |

In the positive row the [jet calculation](AXIS_ZERO_G.md)
also requires \(D_0<1/32\) for \(P_i\le7/4\),
\(D_0<1/128\) for \(P_i\le13/8\) and \(D_0<1/256\)
for \(P_i\le1/4\). The
[uniform displacement test](UNIFORM_MODE.md) requires
\(|G_{xx}(0)|>\sqrt K/2\,000\,000\), strengthened to
\(1/2\,000\,000\) for \(g\le3/5\).
Every stable shot has \(P_i<11/4\) by the [jet proof](TRIJET.md)
and \(D_0<4\) by the [volume calculation](VOLUME_CUT.md).

The [scalar calculation](RATIO_FLOW.md#1-how-the-closed-covers-meet)
gives \(t>28K^2\) on the full stable section. The stronger
inequality \(t>2t_D\) is necessary for stationarity only.
Indeed \(28K^2/t_D=3584m^9(1-m)^3<7/8\).

The [third-vertex calculation](G_VERTEX.md) further restricts a
negative stationary shot to one of three rows. Put \(E=(P_i+D_0)/g\).

| Axis value | Additional necessary conditions |
|---|---|
| \(0<g<1/16\) | \(3V(c+1/3)>\log15\) |
| \(1/16\le g<1/8\) | \(8<E<16,\quad 3V(c+1/3)>\log11\) |
| \(1023/1024<g<1\) | \(P_i+D_0<2^{-40},\quad -171/512<c<-1/3,\quad P_i<2^{-1536},\quad K<2^{-1575}\) |

All three rows imply \(K<2^{-53}\) and \(t<2^{-55}\)
if \(c\le-5/16\). No stationary point is possible at \(c=-1/3\).
The original finite integrations in the second row missed
the interior panel \(8<E<16\), covered later in [G_PANEL](G_PANEL.md).
This derivative test at fixed \(c\) gives no new count at fixed \(t\).

At the other end, [compactness and the vertex estimates](ALL_D.md)
reduce possible stationary sequences as \(K\downarrow0\) to
two open faces. The [zero-\(P_i\) test](ALL_D_P.md) treats one.
The [zero-\(D_0\) test](ZERO_DIRECTION.md) treats the other using
\(8g^2P_i\le e^{-1}\) from the earlier cutoff of \(2z\). Thus for
\(0<K\le K_s\) each signed direction has one simple shot.
The [earlier radial theorem](TAIL_FACES.md) had already given
high-order connectivity near zero.

These exclusions put the stationary set inside a compact subset of
the open parameter domain. Indeed its closure stays away from
the angular endpoints, the two affine ends and \(c=0\).
On the resulting compact angular band the stable tests extend
analytically in local charts away from those ends. The two
[projected sums](D_TURNS.md#4-finite-variation-in-the-angular-parameter)
therefore admit one finite partition into intervals and points
over the full angular range, with zero on the two end intervals.
The final calculation gives zero on every piece.

</details>

### What is now certified in the middle

For \(K=k(m)=8m^3(1-m)^2(1-2m)\), let \(t=\exp(\mathcal U_i-\mathcal U_A)\)
and \(c=(h_{\rm aff}(\mathcal U_i)-h_i)/(\mathcal U_A-\mathcal U_i)\).
For \(|m-7/16|\le1/1024\), the [complete direction count](TUBE.md)
proves the following statements.

* At every signed \(c\ne0\) there is exactly one simple regular
  stable shot. Both projected orders \(B^J_\pm(K)\) vanish.
  The [earlier volume count](INTERMEDIATE.md) gives one shot
  per sign at fixed \(1/16\le t<1\). Volume can turn below this.
* Throughout \(K\in[k(449/1024),k(447/1024)]\), approximately
  \([0.0261658896,0.0268230275]\), the completed fiber at each
  sufficiently high order is a single circle through the two
  Kerr resonances. There are no critical values of \(K\) on this
  band for those orders. The band covers about \(1.497\%\)
  of \(0<K<32/729\), now contained in the upper strip.
* The proof uses [two covers below the volume cutoff](TUBE.md#1-how-the-covers-fit-together),
  a [test before the radial turn](CROSS_CONE.md), and
  [control of the axis mode](MODE_WEDGE.md) followed by
  [a transfer](D_NEXT_AXIS.md) to [a transverse cut](D_NEXT.md).
  [The matching argument](TUBE.md#6-from-the-derivative-to-connectivity)
  makes the high-order statement uniform. It gives no numerical
  order cutoff.

The enlarged strip also contains the wider band
\(.42\le m\le.45\). The earlier estimates on this band give
additional control in the axis variables.

* For \(.42\le m\le.45\), [the double-end transfer](D_TRANSFER.md#3-an-exclusion-in-ordinary-axis-data)
  excludes a projected stationary point if
  \(|g-(1-2m)|\le10^{-6}\) and \(|G_{xx}(0)|\le2.5\cdot10^{-7}\).
  [The small-direction theorem](SMALL_DIRECTION.md) removes the
  condition on \(g\) for \(|G_{xx}(0)|\le10^{-80}\). In particular
  each \(0<|c|\le10^{-84}\) has exactly one simple shot on the
  entire plane, with its sign fixed by \(c\).

The [global comparison](MID_RADIAL.md) and
[finite derivative tests](MID_CONE.md) enter the interior proofs.
The full calculation extends the directional count to every
angular level. The fixed-volume result has its own range.

In [a numerical scan](D_TURNS.md#5-numerical-probes-of-the-derivative)
at 27 angular levels, every one of 9,126 curves showed one observed
exit transition and a positive value of the proxy for the negative
directional derivative at both step sizes. The separate original
projection test discarded 2,143 inconclusive readings. Such sampling
could miss tangencies or separate components. It supplies no additional
certified angular intervals.

## 4. What an interior component would require

The [regular-variation argument](INTERIOR_SUPPORT.md) forces
a nonzero infinitesimal solution on a regular profile of the
component, fixing \(K\) and **both** endpoint slopes on the
normalized interval. Two density variations must have at least
five sign changes combined. There are additional restrictions
on the Hessian of the cap angle and on the cubic arising from
the action.

The [spectral argument](SLOPE_INDEX.md) gives a symmetric system
for these fields and a positive estimate for its scalar equation.
The negative indices of two explicit quadratic forms must differ
at the required profile. This gives local exclusion tests without
computing a derivative of a singular shooting residual.
The exact calculation recovers every homogeneous resonance.
The two example regions illustrate the test. There is no proof
they cover all possible candidates.

The [exact linear test](MODE_INDEX.md) retains the scalar
constraint from the actual oscillation mode. It gives computable
exclusion radii around every homogeneous resonance and a sequence
of finite matrix tests with explicit tail bounds for any regular
profile. The [affine calculation](INTERIOR_AFFINE.md) also
excludes the required field near tilted resonances. The
[axis estimates](AXIS_COMPARISON.md) bound values and derivatives
on increasing segments from either end.

At order zero the [warp-factor test](ORDER_ZERO_WINDOW.md)
rules out the required Jacobi field whenever
\(1/5\le G\le8/35\) throughout the interval. Every compact
detached component must have a profile leaving this window.
The same proof gives a sufficient test using just the slopes
and \(K\). It does not exclude a component that only passes
through the window.

The [support and winding conditions](PERSISTENT_SUPPORT.md),
[finite-wing exclusion](PERSISTENT_WINGS.md) and
[all-angle inequalities](ALL_RADIAL.md) gave necessary tests
for persistence to arbitrarily high orders. The signed projection
now rules out such persistence.

The [moving-ray theorem](RADIAL_OSCILLATOR.md) gives uniform
uniqueness of attached hits on bounded sets of the scaled
shooting directions near the critical ray at high orders. The
[one-axis bound](RADIAL_CURVATURE.md) supplies quantitative
restrictions, including \(K/K_*>0.999\) on the critical ray at
\(n\ge101\). These are local results. A single ray elsewhere
can have [many hits](ADS_RAY_MULTIPLICITY.md) on the same
attached component.

## 5. Verification record

The [combined replay](full_projection_replay.txt) reproduces
the first four rows and the two separate scalar calculations.
See the [commands and scope](FULL_PROJECTION.md#5-verification).
The proof notes give compiler flags, interval assumptions,
source digests and replay instructions. The C++ passes below
use the shared axis and proper-time interval implementation.

| Interval pass | Sectors | Recorded trial steps | Record |
|---|---:|---:|---|
| Positive directions | 504 | 8,892,276 | [Record](plus_flow_tiles.txt) |
| Negative panels | 1,414 | 9,121,372 | [Record](g_panel_tiles.txt) |
| Dominant \(D\) | 149 | 10,768,586 | [Record](d_end_tiles.txt) |
| Dominant \(g\) | 18 | 5,402,398 | [Record](g_end_tiles.txt) |
| Second C–C interval | 264 | 528,992,199 | [Per-task output](cc_second_replay.txt) and [coverage checker](cc_second_log.py) |
| Order two | 192 | 1,043,027 | [Replay](cc_order_two_replay.txt) |
| Order three, negative | 192 | 8,735,973 | [Replay](cc_order_three_replay.txt) |
| Order three, positive, minimum | 192 | 1,828,563 | [Replay](cc_order_three_positive_replay.txt) |
| Order three, positive, transversality | 192 | 35,135,724 | [Replay](cc_order_three_positive_replay.txt) |
| All-order middle rectangle | 384 | 89,690,116 | [Replay](cc_middle_replay.txt) |
| Order four, both orientations | 384 | 537,446,177 | [Replay](cc_order_four_replay.txt) and [coverage checker](cc_order_four.py) |
| Order five, both signs | 384 | 261,009,197 | [Replay](cc_order_five_replay.txt) and [coverage checker](cc_order_five.py) |
| All orders through the endpoint cutoff | 320 | 254,550,779 | [Replay](cc_minimum_replay.txt) and [coverage checker](cc_minimum.py) |
| Order six, negative endpoint above the cutoff | 35 | 326,223,649 | [Replay](cc_order_six_replay.txt) and [coverage checker](cc_order_six.py) |
| Energy bound | 40 | 5,955,333 | [Replay](cc_energy_replay.txt) |
| Radial test through \(255/256\) | 82 | 172,466,587 | [Replay](cc_confined_replay.txt) |
| Twelve zeros of \(L-1\) | 8 | 2,723,648 | [Replay](cc_twelve_zeros_replay.txt) |
| Radial test through \(511/512\) and twelve zeros of \(H\) | 60 | 119,899,139 | [Replay](cc_order_eleven_replay.txt) |

The second interval was covered in parallel pieces with the same
interval tests. Its independent log check verifies exact dyadic
coverage. The four order-two and order-three passes were compiled and
run a second time, reproducing the saved outputs byte for byte.
The later passes used strict floating-point settings. Their
arithmetic assumptions, commands and source hashes are in the
respective proof notes. The log audits check individual rows
for exact sector coverage. They do not rerun the integrations.
The order-six verification subdivided one sector that had
exhausted the step budget. A fresh build then recomputed the
whole refined grid in a single run, matching the 35 saved
rows byte for byte after sorting.

With [the Python requirements](requirements-phase.txt) installed,
the accompanying checks run from this folder.

~~~sh
python3 -B cc_second_log.py
python3 -B cc_order_two.py
python3 -B cc_order_three.py
python3 -B cc_order_three_positive.py
python3 -B verify_nodal_domains.py
python3 -B interior_support.py
python3 -B verify_slope_index.py
python3 -B radial_oscillator.py
python3 -B radial_curvature.py
python3 -B cc_middle_bounds.py
python3 -B cc_order_four.py
python3 -B interior_affine.py
python3 -B interior_ends.py
python3 -B verify_mode_index.py
python3 -B verify_axis_comparison.py
python3 -B persistent_support.py
python3 -B verify_angular_gap.py
python3 -B cc_order_five.py
python3 -B cc_balanced.py
python3 -B cc_minimum.py
python3 -B cc_order_six.py
python3 -B cc_energy.py
python3 -B cc_twelve_zeros.py
python3 -B cc_order_eleven.py
python3 -B finite_vertices.py
python3 -B verify_small_angular_gap.py
python3 -B verify_slope_sum.py
python3 -B order_zero_window.py
python3 -B persistent_wings.py
python3 -B d_turns.py
python3 -B verify_upper_discriminant.py
python3 -B verify_ads_uniform_blocks.py
python3 -B polar_stable.py
python3 -B verify_stable_corridor.py
python3 -B extended_strip.py
python3 -B verify_projected_strip.py
python3 -B mid_radial.py
python3 -B small_direction.py
python3 -B middle_flow.py --jobs 8
python3 -B d_bridge.py
python3 -B d_bridge_transfer.py
~~~

For the new exclusions see [the proof through ten](NINTH_FLOW.md#6-replay-and-consequences),
[the proof through eleven](ELEVENTH_FLOW.md#4-replay),
[the ratio grids](RATIO_FLOW.md#5-replay) and
[the latest extension](DOUBLE_WEDGE.md#4-replay).
They link the full integration commands, prerequisite cone
and axis calculations and the saved interval subdivision records.

The [double-end transfer](D_TRANSFER.md) also requires the
standalone C++ axis check in its final section.
For the interior band see the [intermediate checks](INTERMEDIATE.md#replay)
and the [additional cover and transfer checks](TUBE.md#7-replay-and-scope-of-the-computation).
The latter include [per-tile counts](tube_replay.txt) for 822 tiles
and 1,038,243 terminal boxes.

For the all-angle results see the [replay record](uniform_flow_replay.txt)
and the [per-tile counts](uniform_flow_tiles.txt). The two covers
use 2,365 tiles and 1,097,347 terminal boxes. The additional checks
are in the [incoming and reverse proof](ALL_CONE.md),
[small-direction reduction](ALL_D.md), [the face with \(P=0\)](ALL_D_P.md),
[the other face with \(D_0=0\)](ZERO_DIRECTION.md) and [wing estimates](ALL_RADIAL.md).

For the stronger interior exclusions see the [replay record](compact_flow_replay.txt),
the [six flow grids](compact_flow_tiles.txt), the [physical grid](compact_jets_tiles.txt)
and the [jet calculations](trijet_tiles.txt). The
[small-mode estimates](ALL_MODE.md) and the [larger strip](NEXT_STRIP.md)
have separate replays.

The scripts check algebra, inequalities and particular interval
certificates. The analytic continuation, topology and global
deductions require the written proofs. These results concern
the parameter space of the geometric classification. They do
not change the scope of the [formal milestone](FORMAL_SCOPE.md).
