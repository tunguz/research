# Order two from the positive inward end selected by central flux

Use ordered axes, \(\Lambda=-1,\ c=1\), free endpoint slope ratio,
and \(0<K\le 1/256\). Orient each non-affine order-two match by the
[central flux](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum).
The case of negative inward \(W=G_{xxx}/G\) at this end is
[covered separately](axis.md) including the [low](neg_low.md) and
[high](neg_high.md) supplements. Suppose the selected end has positive
inward \(W\). Call it the left axis. In unit inward slope write
\[
 g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad
 w=p+D,\quad q=D/w,\qquad \lambda=G_{xx}(0)=D-2(1-g)(p-g)<0 .
\]
The [one-end criterion](../README.md#only-one-end-needs-to-pass-the-test)
requires \(dF|_{\ker dK}\ne0\) for the divided shot \(F=I-3\) in
either presentation. This implies regularity and angular submersion.

## Statement and scope

For the positive selected end we use two calculations. The sweep
below proves regularity except possibly in four small subregions.
The [first-node comparison](pinch.md) covers those subregions.

<!-- coverage -->
The [left record](pos_flux.txt) fully covers **2,748 of 2,752** starting
squares. Across all recorded panels there were 37,008,349 leaves, 3,888,005,695 sampled states,
7,928,124 strict derivative tests including 2,877,649 paired tests,
and maximum depth 38. These are counts of interval calculations.

Any failure of this sweep must lie in the [remaining four squares](pos_flux_open.txt).
In each row the displayed ranges give a closed enclosure. Faces
shared with covered squares already pass.

| \(128g\) | Remaining ranges of \(128q\) |
|---|---|
| 0–1 | 50–54 |

Intersecting these squares with the [earlier tilted runs](positive.md#additional-tests-and-the-bounds)
gives the following necessary conditions for failure.
\[
 \begin{gathered}
 0<128g<1,\qquad 50<128q<54,\qquad
 \tfrac{29}{10}K<g<\tfrac{18}{5}K,\qquad .76<w<.86,
 \\
 .95<w+q/2<1.05,\quad .29<D<.36,\quad .43<p<.53,
 \qquad G_x(0)>.41,\quad -.74<\lambda<-.51 .
 \end{gathered}
\]
The [checker](pos_flux.py) bounds the factors of \(K/g=2q(1-q)w^2\)
using monotonicity of \(q(1-q)\) for \(q<1/2\) and exact endpoints
on each tilted run. For \(\lambda\) the coefficient of \(w\) is
\(q-2(1-g)(1-q)<0\). The remaining endpoint derivative is
\(G_x(0)=p-2g(1-g)\). Every run lies within one closed square.
For \(g\le1/128\) the stronger bound \(K<1/380\) follows by checking
\(w+2g\,\partial_gw>0\) there at fixed tilted coordinate and \(q\),
then taking the upper \(g\) endpoint and maximizing \(w\) and
\(q(1-q)\) separately. At a shared edge either adjacent square
can be used. These bounds do not establish that any exceptional
point exists.

The LOWER panels cover \(g\ge1/4096\) throughout this remaining
range. The first-node calculation therefore only needs to consider
\[
       g<1/4096,\qquad K<10/(29\cdot4096)<1/10000.
\]
In particular, this sweep by itself proves regularity of the angular projection on
\(1/10000\le K\le1/256\).
<!-- end coverage -->

## From the earlier cover to this test

Argue by contradiction at a match where both presentations fail the
criterion. The [positive-end restrictions](positive.md#necessary-conditions)
give \(g<1/4,\ p>6/25,\ p-2g(1-g)>1/7,\ w>19/32,\ w+g>45/64,\)
and \(w+4g<21/8\). In addition \(\lambda<0\) implies \(q<2/3\).
Thus we can use \(32\times86\) starting squares of side \(1/128\)
in \(g,q\). For each square use [the 56 tilted intervals](upper.md)
in \(w\), with the same slope clips. The tilt has absolute value at
most one, so \([-1,49]\) in the translated coordinate covers
\(0<w<48\). We include all faces. The numbers from a trial shooting
calculation serve only to choose this tilt. Use the [jet bounds](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
and \(K=2gq(1-q)w^2\) with the lower edge zero for interval rejection.

Write \(dx/ds=\sqrt Q\) and use
\[
 A=\sqrt QG_x,\qquad b=-r=-Q_x/\sqrt Q,\qquad
 U=QG_{xx}=\lambda u,\qquad V=Q^{3/2}W=-\lambda v .
\]
Use the [flux exclusions](../positive_orders/next_sweeps.md#flux-orientation)
including the initial \(q>(1-q)g^3\), and the
[order-two sign sequence, phase test and cap derivative](upper.md#keeping-track-of-order-two).
Apply the [early return inequalities](upper_cone.md) on the last
nodal segment with \(b\ge2,\ U,A>0\). The sign tracking places a
sample there if its earliest compatible quadrant has index at least
four and \(u<0\). All these tests apply to the two angular directions
used in the computation.

For the modes using
\[
 \chi:(\delta g,\delta q,\delta w)=(-g,-3q(1-q),(2-3q)w)/16
\]
we also use the [fixed-slope variation inequality](../positive_orders/negative.md#2-the-two-ways-of-proving-regularity)
in the final segment when \(b\ge9/4,\ G>.60,\ 0<A<.24,\ 0<U<.18\).
Indeed \(W>0\) from the sample to the right end. This gives the
persistence and growth estimates of that argument verbatim. The
number of earlier zeros does not enter. Both \(K\) and \(g^2p\)
are stationary for \(\chi\), as
\((\delta g,\delta p,\delta D)=(-g,2p,-D)/16\).

## Comparing variations at the second node

A further test starts from a sample with \(u>0,\ v<0\). This is
strictly between the two zeros of \(W\), with \(U,V<0\). Apply the
[local tube calculation](pos_flux_right.md#enclosing-the-moving-zero)
in physical variables from this sample to the next zero \(*\).
It gives enclosures there and measurements along the moving section
for the left \(\chi\). Put \(l_*=\log\sqrt{Q_*}\). Define the linear functional
\[
 T=\delta b_*-\tfrac12\delta l_* .
\]
The test accepts only if
\[
 .54<G_*<.80,\qquad .40<b_*<1.20,\qquad
 A_*<-.16,\qquad U_*<-.26,\qquad U_*-A_*<0,\quad
 T<0,\quad \delta l_*>0 .
\]

PAIR, PHASE, CAP and LITE use the stronger left condition
\(\delta b_*<0\), which gives \(T<0\) since \(\delta l_*>0\).
AB, FAST and LOWER test \(T\) directly.

The same zero is the first from the right, where inward \(W<0\).
In that presentation \(r_{\rm in}=b,\ A_{\rm in}=-A\) and \(G,U\)
are unchanged. Thus all the gates in the
[reverse warp bound](neg_low_reverse.md) and the
[right sign theorem](pos_flux_right.md) hold. The right \(\chi\)
gives \(T<0,\ \delta l_*<0\).

By the [rank argument for the two caps](../positive_orders/positive_end.md#the-same-infinitesimal-field-from-both-ends)
the assumed failure forces the left \(\chi\) to extend regularly,
fix the opposite slope, and induce a nonzero multiple of the right
\(\chi\). The compared measurements must then be proportional by
one factor. Indeed \(V_s=-10U\ne0\) at the node, so following it
removes any translation ambiguity. Normalizing the opposite \(Q\)
by the square of its slope changes \(l_*\) by a constant whose
variation vanishes. The two signs of \(T\) require a
positive factor, whereas the two signs of \(\delta l_*\) require
a negative one. This rules out failure in every such box.

## Detecting missing zeros

There is another useful exclusion in the middle of the shot. The
[angle](upper.md#keeping-track-of-order-two) of \((\sqrt{10}\,u,v)\)
has increase at most
\[
 \Delta\big(3.2+1.25\max(3,r_{\mathrm{start}},-r_{\mathrm{end}})\big)
\]
on any part of a step of length \(\Delta\), by the
[bound for \(r\)](bridge.md#locating-the-first-right-node).
Zeros of either coordinate have strictly positive angular velocity.
For \(v\) this follows from \(v_s=10u\) at a zero. For \(u\)
use \(u_s=-Gv\) there. Two successive zeros of the same coordinate
require angular increase \(\pi\).

Start with \(v>0\) before the first node. Sum these step bounds
from the last confirmed positive sample until another strict
\(v>0\) is available. If the sum is below \(3.14\), no zero of
\(v\) was missed and the sum can be reset. The same argument for
\(u<0\) starts at any confirmed pre-node positive sample of \(v\)
with \(u<0\). On an order-two match this would place \(u\) between
its first and second zeros. In particular, at a return \(b\ge3\)
the known signs \(u<0,\ v>0\) contradict either unexpired bound.
For \(v\) there must have been two zeros, and for \(u\) there
must have been two more since the start of the negative run.
Allowing a sum to expire simply loses this exclusion.

### Earlier rejection

Suppose \(u<0\) is still in its first negative run. Before a
second zero of \(v\), \(u\) must rise through zero while \(v<0\).
Then \(j=V/U=-v/u\) starts at \(+\infty\) and must reach zero
by that node. We give two sufficient tests for this to be impossible.
Both use
\[
 B=b_s=b^2/2+2-6G,\qquad B_s=bB-6A,\qquad
 j_s=-10+\tfrac52 b j-Gj^2.
\]
At \(b>2.83\) we have \(B>0\) from \(G<1\). Moreover \(j_s>0\)
at \(j=3\), which already precludes the required crossing.

The first test uses \(b\ge b_0,\ B\ge m\) for any of
\[
  (b_0,m)=(2,1),\quad(2.2,.8),\quad(2.4,.7),\quad(2.6,.6).
\]
This region persists. Indeed at \(B=m\), if \(A>0\) the
[energy inequality](bridge.md#why-the-alternative-suffices-for-a-paired-test)
gives
\[
 \frac{3bA}{2G}< b^2/4+4-6G=2+m-b^2/4,
 \qquad
 \frac{6A}{b}<\frac23\left(\frac{2-m}{b^2}+\frac12\right)
                       (2+m-b^2/4)\le m.
\]
The last bound follows at \(b_0\) and the factors decrease while
positive. For \(A\le0\) we also have \(B_s>0\) at contact.
Throughout the region and up to \(b=2.83\), the derivative of
\(j\) at \(3\) is bounded below by
\(7.5b-13+1.5m-.75b^2>0\), as checked at \(b_0\). This proves
the first test.

The second test uses \(x=2-b^2/4,\ B\ge kx\), for \(b>0\) if
\(k=1\), or \(b\ge b_0\) with
\[
 (b_0,k)=(1.6,3/4),\qquad(2,7/10).
\]
Work up to \(b=\sqrt8\), so \(x\ge0\). At \(B=kx\), for
\(A>0\) the same energy inequality gives
\[
 \frac{6A}{b}<
 \frac{1+k}{3}x\left(1+\frac{2-kx}{4-2x}\right)
 \le k(1+k/2)x .
\]
In fact the bracket is constant for \(k=1\) and increasing
in \(x\) otherwise, so it suffices to check each lower endpoint
of \(b\). This proves \((B-kx)_s>0\) at any first contact with
\(b<\sqrt8\), including \(A\le0\). Beyond that range \(B>0\)
directly. Use \(h=bj\). At \(h=6\) its derivative satisfies
\[
 h_s/b=2+12(B-1)/b^2>0.
\]
For \(b\le\sqrt8\) use \(B\ge kx\) and minimize
\(2-3k+12(2k-1)/b^2\) at \(\sqrt8\). Beyond it \(B>0\)
suffices. Thus \(h\) cannot reach zero either.

## Arithmetic and replay

The [left verifier](pos_flux.cpp) uses the
[initial series](../zero_faces.md), [divided flow](../zero_divided.md)
and [interval arithmetic](../positive_orders/README.md#3-interval-cover-and-arithmetic).
The first direction is the one in [the upper proof](upper.md#one-sign-suffices).
Where a strict comparison uses a decimal threshold at a node or in
a barrier, the [checker](pos_flux.py) places the rational decimal
strictly between the predecessor and successor of the binary64
literal. A strict comparison against the literal thus gives the
required strict comparison against the rational threshold.
The modes differ in step numerator, weight on the translated
\(w\) radius for splitting, and optional tests.

| Mode | Direction | Step numerator | Weight | Additional tests |
|---|---|---:|---:|---|
| FULL | first | .42 | 12 | |
| SHORT | first | .34 | 96 | |
| TINY | first | .29 | 96 | |
| TAIL | \(\chi\) | .29 | 128 | fixed slope |
| PAIR | \(\chi\) | .36 | 16 | fixed slope and moving node |
| PHASE | \(\chi\) | .36 | 16 | PAIR plus both angular sums and first early rejection |
| CAP | \(\chi\) | .36 | 16 | PAIR plus both angular sums and stronger cap bounds |
| LITE | \(\chi\) | .36 | 3 | CAP with different split weights |
| AB | \(\chi\) | .222 | 3 | moving node using \(T\), stronger cap bounds |
| FAST | \(\chi\) | .31 or .222 | 3 | AB with adaptive step |
| LOWER | \(\chi\) | .31 | 3 | AB on \(g\ge1/4096\), adjusted split weights |
| SCALED | \(\chi\) | .334 | 128 | fixed slope with new scales |

The CAP mode uses the second early rejection with \(b\ge 2\) and
\(k=7/10\), plus the [cap and middle-segment barriers](neg_low_phase.md).
For LITE the split weights for \(g,q\) are \(3,1\), respectively.
AB and FAST use weights \(3\) on \(g\) and \(1/16+128r_q\)
on \(q\), where \(r_q\) is the current radius. They retain both
phase sums and also use (2a) of the
[stronger comparison](neg_low_phase.md). At any such cut the known
signs \(u<0, v>0\) justify either unexpired phase test, just as
for \(b\ge3\). The FAST step numerator is .31 for
\(g\)-radius at least \(2^{-18}\) and .222 otherwise.
LOWER takes the AB tests, with unit weight for \(g\), and rejects
boxes whose upper bound on \(g\) is strictly below \(1/4096\).
These excluded boxes remain outside the scope of that record.

The other modes use one plus the absolute tilt coefficient on
each of these axes. The SCALED, AB, FAST and LOWER modes use
\((4,4,1,1/4,1/16)\) as scale factors in the
orthogonalization of the five propagated error columns in
[the divided flow](../zero_divided.cpp). The factors are powers
of two. The [residual test for the computed basis](../zero_interval.md)
is unchanged. It still encloses the actual inverse in these
coordinates for both state and tangent.

The first three modes try degree 12 then degree 22 for initialization.
The other modes use degree 22. Modes with the moving node shorten
the step to at most .091 when \(v<0,\ u>0,\ 5u+v>0\). These
step choices affect efficiency only. Any inconclusive box is
bisected. Each saved panel has finished with no
unresolved leaves and the endpoints of every split checked.
AB, FAST and LOWER permit up to 72 recursive splits. Each split first
checks that the radius being halved is at least \(2^{-45}\).
For the widths with unit odd numerator this gives center
denominator at most \(2^{46}\). The two wide intervals with
initial radii \(6,16.5\) start at \(4\) or above in the tilted
coordinate and cannot require subdivision. Their physical
\(w\) is at least \(3\), impossible by \(w+4g<21/8\).

The [record](pos_flux.txt) gives the mode, integer ranges for \(128g,128q\),
and counts of roots, splits, bounds, escapes, node exclusions,
return exclusions, derivative successes, maximum depth and sampled
states. The optional final column counts moving-node successes
among the derivative successes.

~~~sh
python3 -B research/detached/order_two/pos_flux.py --records-only
python3 -B research/detached/order_two/pos_flux.py --jobs 8
~~~

The first command checks constants and saved records only. The
second repeats the new integrations, including the two right-side
calculations. Append <code>--include-prerequisite</code> to rerun
the earlier [positive cover](positive.md) as well. The result is
computer-assisted and outside Lean.
