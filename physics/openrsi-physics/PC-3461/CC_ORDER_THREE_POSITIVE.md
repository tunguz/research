# Two choices of orientation for the positive sign at order three

In the C–C limit at zero angular constant, take order three and
positive left sign. Both inward signs are positive, so reflection
preserves this locus. Use the notation of
[the negative sign calculation](CC_ORDER_THREE.md). Write
\(\lambda_L,\lambda_R\) for the endpoint values of \(L=P/G\).

**Theorem.** At every such C–C match, an endpoint with smaller
\(\lambda\) gives a regular shooting coordinate. In a tie either
endpoint works. There is precisely one smooth line of matches.
The function
\[
                  f=\min(\lambda_L,\lambda_R)
\]
attains a unique maximum on this line, at the unique symmetric
match. All these matches lift to solutions attached to Kerr at
nearby positive angular levels.

Together with [the negative sign](CC_ORDER_THREE.md), this gives
one circle with its resonances at **every sufficiently small positive
angular level of order three**. Deleting the two resonances gives
one open interval per sign. Each has one reflection-fixed point.
Projection to \(K\) on the additional sheet is regular throughout
this strip. A detached component at order three would have to be
compact in the positive non-affine locus.

The argument uses two interval calculations outside Lean. The
first starts from the side on which a particular logarithmic
velocity at the central extremum is nonnegative. The second starts
from the end with smaller \(\lambda\), which can be a different
end. The common lower bound proved in the first calculation is
independent of either orientation.

## 1. Outer extrema

By [interlacing](SIMPLE_ENDS.md) both \(\lambda_i<1\). If either
is at most \(1/4\), [the first interval theorem](CONNECTED_SHOTS.md)
gives the regular coordinate there. It remains to consider
\[
                 1/4\le\lambda_L,\lambda_R<1 .
\]
The signs of \(d=Q(\log L)_x/2\) are \(+,-,+,-\), with three
interior zeros \(x_1<x_2<x_3\). The signs of
\(z=Q(L-1)+Q_x d+d^2\) are \(+,-,+\), with its two zeros
interlacing the three zeros of \(d\).
The functions \(Y=L^{-1/2}\), \(E=G\sqrt L\) satisfy
\(Y_{xx}/Y=z/Q^2=-3E_{xx}/E\).

On each outer interval \([a,x_1],[x_3,b]\), the average of \(L\)
is 1 by \(d_x=1-L\). Here \(Y\) is strictly convex, so comparison
with the reciprocal square of its endpoint chord gives
\[
             Y(a)Y(x_1)>1,\qquad Y(x_3)Y(b)>1 .
\]
These two interior minima are therefore above \(1/2\), giving
\(L\le4\) everywhere. Also \(E_x>0\) up to \(x_1\), and
\(E_x<0\) from \(x_3\) onward. Indeed the integration argument
for [the first zero of the derivative](CC_ORDER_TWO.md#2-ordered-sign-changes)
uses only the first outer interval, its strict convexity for
\(Y\), the chord estimate and \(Y(a)\le2\). Apply it independently
at both ends.

Use proper time \(dt=\sqrt{2/Q}\,dx\) and variables
\[
 R=Q_x/(2\sqrt{2Q}),\quad P_*=(\log(G^3L))_t,\quad
 H=(\log L)_t,\quad X=2R-P_*-H/2,\quad
 A=P_*+H/2=3 E_t/E,\quad Z=L-1+2RH+H^2/2=z/Q .
\]
As in [the order-two gap estimate](CC_ORDER_TWO.md#2-ordered-sign-changes),
for \(R<-1\) we have
\[
                -B\le H\le 3B,\qquad B=-R-\sqrt{R^2-1}.
\]
Here only \(0<L\le4\) was used.

## 2. The first orientation and a lower bound at the central minimum

Choose the left end so that \(P_*(x_2)\ge0\). This is possible
since the second zero is unchanged by reflection and the velocity
changes sign. For all times up to that zero, \(P_*\ge0\), since
\[
       (P_*/\sqrt Q)_t
          =-(P_*^2+P_*H+H^2)/(3\sqrt Q)\le0 .
\]
We prove \(L(x_2)\ge1/8\).

The first pass of the [interval verifier](cc_order_three_positive.cpp)
uses unit left slope. Let \(y=x-a\) be the inward coordinate.
The starting cut is at \(1/32\le y\le1/4\), or at \(y=1/2\)
with \(\lambda_L>17/20\). Up to this cut
\[
         Q\ge y(1-y),\quad Q_x\le1+4y
\]
by \(Q_{xx}=6G-2\), \(0<G<1\). From \(d_x=1-L\) we have
\(d\le y\), giving \(L\le\lambda_L/(1-y)^2\) after integration.
Now \(d\ge -y^2/(1-y)\), so
\[
       L(y)\ge\lambda_L\exp\big(-y^2/(1-y)^2\big).
\]
In particular \(L>1/8\) throughout this initial segment, using
\(e^{-1/9}\ge 8/9\) in the short case and \(e<3\) in the long
case. At the cut \(R\le4\), since \((1+4y)^2\le128y(1-y)\)
on \([1/32,1/2]\) by checking the endpoints. Hence \(R\le4\)
thereafter by \(R_t=(3G-1)/2-R^2\le1-R^2\).

The verifier stops when it observes \(P_*<0\), or a strict
negative \(H\) followed by a strict positive \(H\). Either implies
we are past \(x_2\). It also stops on exclusion of a match by
the independent tests in §4. At every sampled cut where it
advances in proper time it requires
\[
                         L>0.14999 .
\]
A failed comparison requires subdivision. A flow cut that is
split without an advance is retested on each child. Consecutive
samples along an accepted trajectory are at most \(1/4\) time apart.

The pre-cut estimate already handles a minimum before or at the
initial cut. For a later minimum write \(\tau\)
for its proper time and \(s\le\tau\) for the last sampled cut
before or at it. A matching trajectory cannot trigger any exclusion.
The two stopping rules for this orientation can only fire strictly
after the central minimum. Thus the trajectory must have an advance
from the sampled cut at \(s\), with the displayed lower bound, and
\(\tau-s\le1/4\). Integrate \(H_t+RH=1-L\) backward from
\(H(\tau)=0\) to get
\[
       H(t)\ge -(\tau-t)\exp(4(\tau-t))\quad(s\le t\le\tau).
\]
It follows that \(L(s)\le L(\tau)\exp(3/32)\). If
\(L(\tau)<1/8\), then \(L(s)<4/29<0.14999\), a contradiction.
This is the only interior minimum of \(L\). In either orientation
we therefore have
\[
              1/8\le L\le4,\qquad G\le15/16.
\]
The upper bound on \(G\) follows at its maximum as in
[the negative sign proof](CC_ORDER_THREE.md#1-bounds-from-the-two-outer-extrema).

## 3. The second orientation and transversality

Now choose \(\lambda_L\le\lambda_R\). Count strict alternating
samples of \(H\) starting with a negative sample. Four are
impossible. After three samples we have passed \(x_3\), so
\(Z>0\), \(A<0\), and \(L\) decreases to
\(\lambda_R\ge\lambda_L\). At \(R<-1\) the gap bound sharpens to
\(-7B/8\le H\le3B\). There is also a necessary condition
independent of the sign count,
\[
                      L\ge\lambda_L (1-B^2)^3.                 \tag{1}
\]
Indeed \(u=-R>1\) satisfies \(u_t\ge u^2-1\) thereafter and
tends to infinity at the simple right axis. Integrating the
upper bound on \(H\) gives
\[
 \log(\lambda_R/L)\le 3\int_u^\infty
             \frac{v-\sqrt{v^2-1}}{v^2-1}\,dv
                 =-3\log(1-B^2) .
\]
This proves (1). The [symbolic checks](cc_order_three_positive.py)
include the primitive and the bounds in §2.

The second pass uses these inequalities and the independent
tests of §4. At \(X>3\) the code transfers both reference shot
and radial tangent to the
[terminal derivative test](SIMPLE_RAYS.md). For any actual match
the result proves a nonzero derivative of the matching residual
with respect to \(p\) at fixed \(\lambda_L\). In particular
\((\lambda_L,K)\) are local coordinates on the matched space
through \(K=0\), by the [C–C shooting construction](DETACHED_CONNECTIVITY.md#1-the-cc-zero-set).
The argument applies in each orientation when the endpoint
values agree.

## 4. Coverage and common tests

Both passes use pair 4 of [the axis series](verify_tail_faces.cpp),
\[
       g=0,\quad p=r,\quad D=r\theta,\qquad
       0\le r\le8,\quad 1/2\le\theta\le2 .
\]
Coverage follows from \(3p/16+D/48\le1\) and
\(\theta=2\lambda_L\) as at [order two](CC_ORDER_TWO.md#4-exhausting-the-rectangle).
Conclusions concern \(r>0,\theta<2\). No division by
\(2-\theta\) occurs. The half-unit cut uses the same degree
35 series with its interval majorants verified on the particular
box. Otherwise the standard pair 4 cuts are used.

Independent exclusions in both passes are the bounds
\(0<G<1\), \(0<L\le4\), the terminal gap test of §1, the
[earlier exclusions](SIMPLE_RAYS.md#3-earlier-exclusions)
for two simple ends, and the [58-step Sturm test](CC_ORDER_THREE.md#2-a-sharper-time-bound-near-the-double-end).
That test uses only the nontriviality of the oscillator and its
three interior zeros. The first pass uses no tangent information.
The second keeps the derivative with respect to \(r=p\), at
fixed \(\theta\), as required in §3. It calls the unchanged
terminal implementation, including any transfers to the six
gates of [the first interval replay](connected_shots_replay.txt).
Splitting a flow enclosure retains the same sign and Sturm
history in each child. Any inconclusive attempt requires both
subboxes to pass.

## 5. From local coordinates to a single line

The two-ended [C–C topology theorem](DETACHED_CONNECTIVITY.md)
gives one component with unbounded log slope ratio and at most
finitely many other compact components. All matches are regular
by §3 and the [first interval theorem](CONNECTED_SHOTS.md).
At a local minimum of \(f\), any endpoint value attaining the
minimum would itself have a local minimum, since both values are
at least \(f\). This contradicts its being a regular coordinate.
Thus no compact component exists. The whole space is a smooth
line.

At each end of the line, \(f\to0\) by the type-1 end description
for positive sign. Consequently \(f\) attains a maximum. Two
maximizers would give a local minimum between them, including
the possibility of a constant interval. Hence the maximizer is
unique, and reflection fixes it. Reflection exchanges the two
ends, so as a decreasing involution of the line it has no other
fixed point.

From any match follow a compact segment of the line to an end
region with \(f<1/4\). The local coordinates in §3 or the first
interval theorem continue this path at sufficiently small positive
\(K\). Concretely, a finite chain of overlapping product charts
along the segment suffices. Continue a common point of each
successive overlap into positive levels and join those points in
each chart at fixed \(K\). The end region is attached at that
level by the first interval theorem. This gives attachment and
regularity of projection for all sufficiently close positive
solutions.

The [small-level exhaustion for the negative sign](CC_ORDER_THREE.md#4-consequences)
now works for the positive sign too. Its only sign-specific
C–C input is precisely the last conclusion. The two closed signed
intervals meet only at the resonances, completing the circle
and proving the other assertions about positive angular levels.

## 6. Replay

~~~sh
python3 -B cc_order_three_positive.py
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread cc_order_three_positive.cpp -o /tmp/cc-three-positive
/tmp/cc-three-positive
~~~

The first command requires SymPy. Use assertions, IEEE binary64
with nearest rounding, correctly rounded square root and gradual
underflow, without reassociation, excess precision or contraction.
The [finite-cap arithmetic proof](SIMPLE_RAYS.md#7-arithmetic-and-replay)
applies to both passes. Each starts with the exact intervals
\([i/128,(i+1)/128]\) for \(64\le i<256\), checked at the
endpoints. The first pass uses the binary64 threshold 0.15,
strictly above 0.14999. The Sturm threshold 0.53999 is strictly
below \(27/50\). Other exclusions use the same comparison margins
as the shared implementation. The five workers have independent
boxes. The driver requires every sector of both passes to succeed.

On 12 December 2026 the symbolic checks passed and the
[strict interval replay](cc_order_three_positive_replay.txt)
exited 0 on arm64 with Apple Clang 21.0.0.

| Pass | Sectors | Boxes visited | Propagated | Sturm exclusions | Trial steps |
|---|---:|---:|---:|---:|---:|
| Central minimum | 192 | 19,126 | 9,083 | 25 | 1,828,563 |
| Transversality | 192 | 109,912 | 54,476 | 26 | 35,135,724 |

The checked interval sources have the following SHA-256 digests.

~~~text
25960ba948b62ac070513397b55fd506b962066339f4e2f229a53c4518ac12f9  cc_order_three_positive.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~
