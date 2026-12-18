# Order three from the negative inward end

Use ordered axes, \(\Lambda=-1,\ c=1\), with free slope ratio.
Let \(W=G_{xxx}/G\) and call the sign of \(W\) in the inward
coordinate at the first axis the ordered sign. Take
\[
 m=18/59,\qquad K_3=8m^3(1-m)^2(1-2m)=1803860928/42180533641.
\]

**Computer-assisted result.** For every \(1/32\le K<K_3\) the
negative order-three fiber is one open arc. Its two ends are the
two affine marks at the same level. In particular no detached
component of this sign meets \(K\ge1/32\). The counts above
resonance follow from the [global theorem](../../../THREE_GLOBAL.md).

## Choosing an axis and a variation

For a non-affine order-three profile, \(W\) has three simple zeros
in the open interval. It changes sign from the left to the right
in a fixed coordinate. Reversal of the inward coordinate also
changes its sign, so both inward values are negative. One successful
presentation suffices by [analytic reversal](../README.md#only-one-end-needs-to-pass-the-test).
The target is a nonzero derivative of the [divided
shot](../../../UNIFORM_SHOT.md) \(F=I-4\) on \(\ker dK\).

Write
\[
 g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad
 w=p+D,\quad q=D/w,\qquad K=2gq(1-q)w^2.
\]
The regular jet gives \(\lambda=G_{xx}(0)=D-2(1-g)(p-g)>0\).
For either inward end the
[regular estimates](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
give
\[
 0<g,q<1,\qquad 0<w<48,\qquad g/2+3p/16+D/48\le1
\]
after normalizing the inward slope of \(Q\) to one.
As in the [order-two calculation](../order_two/upper.md#one-sign-suffices),
use the direction
\[
 \dot g=ag(1-g),\quad \dot q=dq(1-q),\quad
 \dot w=-\tfrac12 w((1-g)a+(1-2q)d).
\]
This preserves \(K\) to first order for arbitrary binary constants
\(a,d\). The default direction takes
\((g_0-m,q_0-23/82)/4\) rounded in binary64 at the center of
each initial square. At the seed \(p=2m(1-m),\ D=p(1-2m)\),
hence \(q=23/82\).

## Lower band from the middle zero

For \(1/32\le K\le5/128\) choose the inward end with
\(r=Q_x/\sqrt Q\ge0\) at the **second** zero of \(W\). This zero
is invariant under reversal, which negates \(r\). Either end is
allowed at equality. The [middle-zero argument](middle.md)
applies with both its step and curvature comparisons. The
[solver](middle.cpp) uses the curvature mode with an extra
input exclusion for \(\lambda\le0\). It checks all \(128^2\)
unit squares in \((128g,128q)\), without using a flux choice.
Its step numerator is .37 and it updates the default direction
at the center of every subdivision.

The [middle-zero record](negative_middle.txt) contains
4,096 panels with 6,577,727 leaves, 742,828 strict
derivative tests, 554,693,460 sampled states and maximum depth 25.

## Upper band from central flux

Let \(H_*=3081514185994373/72057594037927936\), the binary64 value
of \(.0427646\). For \(5/128\le K\le H_*\) select the end by
[central flux](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum).
This axis satisfies
\[
           0<g<7/8,\qquad q>(1-q)g^3 .
\]
The following tests and interval cover apply to this choice only.
With \(dx/ds=\sqrt Q\), set
\[
 A=\sqrt QG_x,\quad r=Q_x/\sqrt Q,\quad
 U=QG_{xx}=\lambda u,\quad V=Q^{3/2}W=-\lambda v,\quad b=-r.
\]
In the interior require \(0<G<1\) and
\[
 H=GP=G(2G(1-G)+rA+U)-A^2>0,\qquad 8GH\le1
\]
by [log concavity and energy](../../../FIXED_AXIS.md#2-locating-the-high-orders).
Use the [interior exclusions for the selected
axis](../positive_orders/next_sweeps.md#flux-orientation). These
use the choice of axis and the field equations at every order.

The order-three sectors for \((u,v)\) are
\[
 (+,+),\ (-,+),\ (-,-),\ (+,-),\ (+,+),\ (-,+),\ (-,-),\ (+,-).
\]
Indeed \(v_s=10u-3rv/2\) gives the signs of \(u\) at the three
successive zeros of \(v\). Between these zeros or axes,
\(G_{xx}\) is strictly monotone since \(G_{xxx}=GW\). The
final inward curvature is positive. Count sectors starting from
zero. Retain at each sample the earliest compatible index at least
the previous one, permitting either sign at zero. This is a lower
bound on the true sector by induction. Reaching eight excludes
a match. An index at least six together with \(u>0\) places a
sample in the final sector.

An additional test excludes a single observed sign change.
The initial cap at \(r\ge32\) and final cap at \(r\le-3\)
have no mode zeros by the [ratio
barriers](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section),
including after reversal. On any integration step where
\(\Delta s(3+|r_{\rm start}|)\le11/8\), the argument of
\(\sqrt{10}u+i v\) increases by less than \(\pi\) on every
subinterval by the [angle estimate](../order_two/upper.md#keeping-track-of-order-two).
At each zero of \(v\) its crossing speed is positive, so two
zeros in one step are impossible. Suppose the guard passes for
every step up to the final cap. If the sampled \(v\) signs are
all definite and consist of positives followed by negatives,
possibly an empty suffix, the number of interior zeros is at most
one. This is incompatible with order three. An uncertain sign
or failed step guard disables this exclusion.

### The final sector

At the outgoing end, the physical mode \(W\) is positive, as in
the [order-two early return proof](../order_two/upper_cone.md).
When the last sector is certified and \(A>0\), we have
\(U,V,A>0\). Use its barriers and both fixed-\(b\) variation
tests with the same thresholds. In particular \(j=V/U=-v/u<3\)
at \(b\ge9/4\), so \(v+3u<0\) excludes a match. For the
[ordinary cap](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
at \(b\ge3\), require \(u>0,v<0\) and
\(h=bv/u\in[-6,-2]\). At \(b\ge4\) replace this by \([-4,-3]\).
The signs are those of the final sector. The ratio and
absolute-value variation bounds are unchanged by simultaneous
sign reversal. In particular when \(|bA|<2, |b^2U|<3\), require
\[
 |b\delta v-h\delta u|\le 12|u|\max(|\delta G|,|b\delta A|/8,
                       |b^2\delta U|/20)
\]
for regular cap variations at fixed \(b\). The code implements
\(\delta U=\lambda\delta u+u\delta\lambda\). If \(dF\) vanished on
the chosen direction, it would give such a regular variation by the [cap inverse
argument](../order_two/upper.md#return-and-coverage). Strict
violation therefore passes the derivative test.

### Upper interval cover

Cover the 14,336 unit squares in \((128g,128q)\) by panels in
the [record](negative.txt). Every square uses the same 56
closed initial intervals in the translated coordinate
\(z=w-s_0(g-g_0)-t_0(q-q_0)\) as in the [upper
sweep](../order_two/upper.md). The trial shots use the interface
between ranks three and four to calculate \(s_0,t_0\). Each is
clipped to \([-128,128]\). The shift has magnitude at most one,
so the intervals from \(-1\) through 49 cover all admissible
\(w\). Trial decisions have no bearing on the proof. The
[solver](negative.cpp) uses the [initialization and interval
arithmetic](../positive_orders/README.md#3-interval-cover-and-arithmetic)
of the order-one calculation. The step numerator is .42. Bisect
on the largest weighted radius with weights
\((1+|s_0|,1+|t_0|,12)\). Before a split at depth at most 67,
the product of the weighted radii is at least
\(2^{-8-8-6-67}>2^{-90}\). Thus their maximum exceeds \(2^{-30}\),
and the selected radius exceeds \(2^{-38}\) since the weights are at
most 129. Even after halving, the odd numerator of a radius is at
most 33 and its denominator at most \(2^{45}\). All centers and
endpoints are therefore exact, since \(49\cdot2^{45}<2^{53}\).
The solver verifies the parent and child endpoint identities.

DIRECT and FLAT panels use the default direction. CENTER obtains
a new direction on each subdivision from the current center
\((g_c,q_c)\). Divide
\[
 ((g_c-m)q_c(1-q_c),(q_c-23/82)g_c(1-g_c))
\]
by 16 times the maximum of the two absolute values and \(10^{-16}\).
Use the rounded coefficients as constants. FLAT and CENTER also
bound \(K\) by its center value plus the interval Jacobian
times the deviation from center. In \((g,q,z)\) its entries are
\[
 2q(1-q)w(w+2s_0g),\quad
 2gw((1-2q)w+2t_0q(1-q)),\quad 4gq(1-q)w.
\]
This additional mean-value bound avoids losing cancellation
near the upper resonance. The depth limit is 43
for DIRECT and 68 for FLAT and CENTER. Any unresolved box at the
limit aborts the proof.

The 316 FLAT panels use \(5/128\) as the lower bound. The 115
DIRECT and 16 CENTER panels cover the wider range starting at
\(1/32\). Thus the 447 panels cover a common band starting at
\(5/128\). Together they have 11,145,032 leaves with 2,489,080
strict derivative tests, 876,043,350 sampled states and maximum
depth 42.

## Record format

In both records each retained line gives the mode, a success label, the lower
and upper grid indices of \(g,q\), the number of starting boxes,
the split count, five terminal counts (input bounds, escape, node
or orientation, return, strict derivative), maximum depth and
sampled states. The five terminal counts sum to the number of
starting boxes plus the splits. Every root is a closed interval
product, including the faces shared by different panels.

## Transport to the next interval

Write \(\epsilon=11/696200\) and \(L=K_3e^{-\epsilon}\).
Both axis choices give a derivative test at \(5/128\).
Since one axis at each profile suffices, the two calculations
together cover \([1/32,H_*]\). The upper bound \(H_*\) lies
strictly between \(K_3/(1+\epsilon)\) and \(K_3\). Since
\(e^\epsilon>1+\epsilon\) this overlaps the
[order-three disk theorem](../../../THREE_WIDE.md), which gives
one negative open arc at \(L\). Completing this arc by the
two affine marks gives a closed interval.

For \(1/32\le K\le L\) the negative side completed by the
affine marks is compact by [fixed-order
compactness](../../../COMPACTNESS.md). At its non-affine profiles
the interval test gives a smooth surface with \(K\) a submersion.
At each affine mark the [bifurcation chart](../../../BIFURCATION.md)
has coordinates \((K,\lambda)\), with the completed negative side
given by \(\lambda\ge0\). As in the [negative order-one
argument](../positive_orders/negative.md#4-passing-to-the-negative-arc),
lift the unit vector of the angular coordinate, tangent to both
marked curves. Its flow transports the entire completed fiber at
\(L\) to every lower level in this band. Deleting the marks leaves
one open arc, both ends meeting Kerr. Above the band, attachment
already follows from the disk theorem.

## Replay

From PC-3461, with Python assertions enabled, SymPy and Clang
supporting C++20, use the following commands.

~~~sh
python3 -B research/detached/order_three/negative.py --records-only
python3 -B research/detached/order_three/negative.py --jobs 8
~~~

The first command checks the constants, symbolic identities and
recorded subdivision totals, including exact panel placement.
The second compiles both solvers and reruns every integration.
The estimates, transport argument and interval calculations are
outside Lean.
