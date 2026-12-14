# An all-order shooting test from a minimizing endpoint

For a non-affine C–C match at zero angular constant, write
\(\lambda_i\) for the two endpoint values of \(L=P/G\). Order
means the number of interior zeros of \(W=G_{xxx}/G\). Put
\[
             f_i=\min(\lambda_i,1/\lambda_i),\qquad
             f=\min(f_L,f_R).
\]
An endpoint attaining \(f\) is called minimizing. The two endpoints
may tie. The [interlacing theorem](SIMPLE_ENDS.md) gives
\(0<f_i<1\).

**Theorem.** At **every order and sign**, if \(f\le7/8\),
each minimizing endpoint is a regular shooting coordinate.
The C–C match is transverse, and the local matched space through
the boundary has coordinates \((f_i,K)\) for the chosen endpoint.
The match lies on the component with two unbounded log-slope
ends. All sufficiently near positive profiles are connected to
a resonance at their own angular level and are regular for the
angular projection on the additional sheet.

Consequently any compact C–C component, nontransverse C–C point,
or C–C limit of detached solutions at fixed order must have
\[
                 7/8<\lambda_L,\lambda_R<8/7 .                  \tag{1}
\]
The proof also confines an unresolved sequence of nonregular
positive profiles tending to a C–C limit to this same range.
The result applies to both parities and requires no bound on
the number of zeros. The comparison and the verified interval
calculation are outside Lean.

The [additional sectors](CC_MINIMUM_EXTENSION.md) now extend
all these conclusions through \(f\le59/64\), and the
[energy sweep](CC_ENERGY.md) reaches \(255/256\). The original
interval and replay below remain the first part of that proof.

## 1. Comparisons independent of order

Orient the profile so the left endpoint is minimizing. If
\(f\le1/4\), the [first interval](CONNECTED_SHOTS.md) or
[second interval](CC_SECOND_EDGE.md) gives the conclusion.
The second interval is only needed at orders at least two
by interlacing. Suppose now \(1/4\le f\le7/8\). The main
advantage of this orientation is that both endpoints obey
\[
                     f\le\lambda_i\le1/f .
\]
By [the middle rectangle bounds](CC_MIDDLE_BOUNDS.md),
\[
             1/8\le L\le4,\qquad G\le15/16,\qquad
             L+2H^2/3<4\quad\text{in the interior}.
\]
Here \(dt=\sqrt{2/Q}\,dx\) and
\[
   H=(\log L)_t,\quad R=Q_x/(2\sqrt{2Q}),\quad
   p=(\log(G^3L))_t,\quad X=2R-p-H/2 .
\]
At \(R<-1\), put \(B=-R-\sqrt{R^2-1}\) and \(y=1-B^2\).
The [terminal gap bound](CC_ORDER_TWO.md#2-ordered-sign-changes)
gives \(-7B/8\le H\le3B\).
The [terminal primitive](CC_ORDER_THREE_POSITIVE.md#3-the-second-orientation-and-transversality)
gives \(\int_t^{t_R} B\,dt\le-\log y\) to the right axis.
Integrating \(-B\le H\le3B\) therefore gives
\[
                       f y^3\le L\le1/(f y).                   \tag{2}
\]
Since \((-R)_t\ge R^2-1\), \(B\) decreases and \(y\) increases
along the remaining trajectory. Thus the bounds (2), with the
current value of \(y\), apply throughout that trajectory.
Apply the terminal gap bound once more, now with those bounds
on \(L\), to obtain
\[
                (f y^3-1)B\le H\le(1/(f y)-1)B .             \tag{3}
\]
These comparisons use no sign samples. A lower bound on \(f\)
over the box suffices in every occurrence.

## 2. Two sheared rectangles and the long passage

In unit inward slope and inward volume distance use
\(p_0=G_x(0),\ D=G_{xx}(0)+2p_0\).
The left value of \(L\) is \(D/(2p_0)\). The necessary
\(3p_0/16+D/48\le1\) and the expression for \(f=f_L\)
give two covering rectangles in the notation of the
[axis series](verify_tail_faces.cpp).

| Pair | \((p_0,D)\) | \(r\) | \(\theta\) | \(f\) |
|---|---|---|---|---|
| 4 | \((r,r\theta)\) | \([0,8]\) | \([1/2,7/4]\) | \(\theta/2\) |
| 5 | \((r\theta,r)\) | \([0,64]\) | \([1/8,7/16]\) | \(2\theta\) |

Only positive \(r\) is used in deducing the theorem.
The [verifier](cc_minimum.cpp) uses the same
[sheared coverage](CC_ORDER_FIVE.md#3-a-shear-preserving-the-radial-derivative)
as at order five. To recall the construction, the inner portion
of a radial interval is parametrized by
\[
              r=u+\sigma(\theta-\theta_0),\qquad
              1/8\le u\le9/8,\quad |\sigma|\le8 .
\]
The shift is at most \(1/32\). This includes the full radial
interval \([5/32,35/32]\) at every angle, with overlap on both
sides with the ordinary cover. The choice of direction uses a
numerical pilot with no accuracy requirement. The derivative
columns used in the verified axis series are \((1,0)\) and
\((\sigma,1)\), and the derivative propagated in the matching
test is \(\partial_u=\partial_r\) at fixed \(\theta\).
The actual series, including the interval majorants on each
box, is evaluated independently of the pilot trajectory.

The tests are the jet bound, §1 and the
[earlier necessary conditions](SIMPLE_RAYS.md#3-earlier-exclusions)
for a C terminal end. With positive \(X\) the verifier may
transfer to the terminal coordinates of that calculation.
In particular it transfers for \(X>3\), or for \(X>0.94\)
and \(p>-0.16\). These numerical thresholds only choose the
transfer point. The same regular change of coordinates and
tangent map are evaluated by interval arithmetic there.
Every successful terminal test is an exclusion of the reference
or the radial tangent, or a transfer to one of the
[certified gates](SIMPLE_RAYS.md#5-the-finite-tests) with
[the previous replay](connected_shots_replay.txt).
The third gate includes the invariant region at \(E_+\).
It controls passages of unbounded duration by the
[stable cone and exit test](SIMPLE_RAYS.md#4-arbitrarily-long-passages).
There is no time or nodal cutoff on solutions. An inconclusive
integration, including exhaustion of a computational budget,
requires both subdivisions of the initial box to pass.

It follows that on any actual matching shot the radial derivative
of the matching residual is nonzero. It is a positive multiple
of \(\partial_{p_0}\) at fixed \(\lambda_L\). Since \(f_L\) is
a regular function of \(\lambda_L\) on each open side of one,
the [C–C matching construction](DETACHED_CONNECTIVITY.md#1-the-cc-zero-set)
gives the claimed local coordinates.

## 3. Reaching the outer charts

Fix an order and sign. On the set \(f\le7/8\) every point
is regular, so this part of the matched locus is locally
contained in smooth arcs. There are no local minima of \(f\)
on the full locus at such points. Any endpoint function attaining
a local minimum value of \(f\) would itself attain a local minimum
there, contrary to its nonzero derivative. Every point has at
least one local direction of strict decrease. At a tie this
follows by taking the minimum of the two functions with nonzero
derivatives, whether their derivatives agree in sign or differ.

A compact C–C component meeting this set would attain a minimum
in the set. This rules it out by the preceding argument. By
[the C–C topology theorem](DETACHED_CONNECTIVITY.md), every
point in the set therefore lies on the unique component with
two unbounded log-slope ends. Moreover from any such point with
\(f>1/4\), one can descend along a regular arc to \(f=1/4\).
Indeed the truncated set \(1/4\le f\le7/8\) is compact by
the two end descriptions, and is a finite graph by the
semianalytic structure. A local direction of decrease cannot
turn upward before reaching the lower cut, since that would
give a local minimum. Equivalently, split the finite graph into
monotone arcs for \(f\) and continue down at each vertex.
Constant arcs in this region are impossible by the derivative
test.

This gives a compact path to a point in one of the two outer
charts. As in [the fixed-level continuation](CC_ORDER_THREE_POSITIVE.md#5-from-local-coordinates-to-a-single-line),
a finite chain of overlapping product charts lifts this path at
nearby positive \(K\). At its outer endpoint the positive lift
connects to a resonance at that same level. The implicit charts
give regularity of projection for all the nearby positive points.
This proves the theorem and the restriction (1).

### Counts in the region covered at every order

There is an immediate counting consequence that does not require
the whole C–C locus to be smooth. Fix an allowed order and left
sign, and let \(M\) be the **maximum on the two-ended component**
of \(f\). It exists since \(f\to0\) at both ends. For every
\(0<c\le7/8\), the number of matches on the entire signed locus
with \(f=c\) is
\[
       \begin{cases}
          2& c<M,\\
          1& c=M,\\
          0& c>M .
       \end{cases}
\]
In the first case the two matches lie on disjoint arcs on which
\(f\) runs strictly monotonically from zero to \(c\). If
\(M>7/8\), deleting the two open tails \(f<7/8\) from the
two-ended component leaves a connected compact set. This last
conclusion does not concern possible separate compact components.

To see this, compact components make no contribution by §3.
Use the [finite graph with two ends](DETACHED_CONNECTIVITY.md)
for the remaining component. Every point at or below the cutoff
has a regular curve neighborhood and admits strict local decrease.
At a tie either there is strict monotonicity or a strict local
maximum. By local analyticity one can subdivide a compact band
\(0<c_1\le f\le c\) into finitely many strictly monotone edges.
There are no constant edges there. The two end descriptions
allow the same continuation toward \(f=0\). Thus each downward
direction at \(f=c\) leads strictly down to one of the two ends.
Two such paths cannot merge, since that would require a branch
point, a local minimum or overlapping monotone segments which,
traced backwards, have a unique continuation up to \(c\).
In particular there are at most two such directions in total.
If \(c<M\), each end must cross \(c\) on its way to a higher
point, giving both crossings. They cannot be the same point,
since a local maximum at \(c\) with the two descending tails
would already be a whole component. If \(c=M\), every maximum
uses two directions, so it is unique. Finally the two open
tails at the cutoff each attach at just one point. Contracting
each to that point gives a continuous retraction onto the
claimed compact set.

## 4. Replay

~~~sh
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread cc_minimum.cpp -o /tmp/cc-minimum
/tmp/cc-minimum
python3 -B cc_minimum.py
~~~

The last command uses SymPy and audits the
[stored replay](cc_minimum_replay.txt). Use assertions, IEEE
binary64 with nearest rounding, correctly rounded square root
and gradual underflow, without reassociation, excess precision
or contraction. The shared arithmetic proof is in
[the finite-cap note](SIMPLE_RAYS.md#7-arithmetic-and-replay).
The initial exact dyadic angular intervals are
\([i/d,(i+1)/d]\) with \(64\le i<224\), \(d=128\) in pair 4
and \(d=512\) in pair 5. The six workers use independent boxes.
Each replay row gives verdict, pair, index, boxes visited,
boxes propagated, transfers to the terminal chart in successful
probes and trial steps. All 320 sectors must pass. See also
the independent [middle bound replay](cc_middle_replay.txt) and
the [second interval replay](cc_second_replay.txt).
The source SHA-256 digests are

~~~text
6b1de3197021d220ae2555374267512b125a6bf641114e45cc9e7b8404083cae  cc_minimum.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~

On 12 December 2026 the strict replay exited 0 on arm64 with
Apple Clang 21.0.0. The symbolic checks and replay audit passed.

| Pair | Sectors | Boxes visited | Propagated | Transfers | Trial steps |
|---|---:|---:|---:|---:|---:|
| 4 | 160 | 600,158 | 299,279 | 453,886 | 102,254,519 |
| 5 | 160 | 947,648 | 472,544 | 938,782 | 152,296,260 |
