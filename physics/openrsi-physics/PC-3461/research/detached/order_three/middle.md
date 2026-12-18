# Order three from the middle zero

Take ordered axes, \(\Lambda=-1,\ c=1\) and free endpoint slope ratio.
A complete non-affine profile of order three has three simple interior
zeros of \(W=G_{xxx}/G\). At the **second** one choose the orientation
with \(r=Q_x/\sqrt Q\ge0\). Reversal preserves the inward sign of
\(W\) and negates \(r\) there. If \(r=0\) either orientation works.
No central flux inequality is assumed. One [passing angular
derivative](../README.md#only-one-end-needs-to-pass-the-test) in this
orientation proves regularity in both presentations.

## Two tests for the choice of axis

Normalize the initial inward slope to one and use
\[
 dx/ds=\sqrt Q,\quad A=\sqrt QG_x,\quad
 U=QG_{xx}=\lambda u,\quad V=Q^{3/2}W=-\lambda v,
 \qquad \lambda=G_{xx}(0)\ne0.
\]
We have \(0<G<1\) and
\[
 G_s=A,\quad r_s=6G-2-r^2/2,\quad
 A_s=rA/2+U,\quad u_s=ru-Gv,\quad v_s=10u-3rv/2 .
\]
The signs of \(v\) on its successive nodal segments are \(+,-,+,-\).
Therefore **any** two samples in increasing time with \(v<0\) followed
by \(v>0\) strictly bracket the middle zero and no other zero.
The following tests exclude the chosen orientation on such a bracket.

1. **Step comparison.** On a step of length \(h\le.51\) with initial
   and final values \(r_a,r_b\), either of
   \[
                  r_a+4h<0,\qquad r_b+9h/4<0
   \]
   ensures \(r<0\) throughout the step. The first uses \(r_s<4\).
   For the second, any nonnegative value during the step implies
   \(r_b\ge-2\tan h\), by comparison with \(y_s=-2-y^2/2\).
   On this range \(2\tan h\le 9h/4\), by
   \(\sin h\le h-h^3/6+h^5/120\) and \(\cos h\ge 1-h^2/2\).
   If every step from a negative sample to a positive one passes
   either test then \(r\) cannot be nonnegative at the middle zero.
   The solver drops the flag whenever a step fails both tests, and
   can start over at any later negative sample.

2. **Curvature comparison.** Suppose also \(u>0\) at both samples.
   Since \((u/Q)_s=-Gv/Q\), this quotient first increases and then
   decreases, so it stays positive. For \(\lambda<0\) the warp is
   strictly concave in \(x\). If \(G>1/3\) at both samples, then
   \(G>1/3\) throughout. At any zero of \(r\) we have \(r_s>0\), so
   a negative final \(r\) forces \(r<0\) on the whole bracket.
   For \(\lambda>0\) the warp is strictly convex. If both samples
   have \(G<1/3\) and the initial \(r\) is negative, then
   \(r_s<0\) throughout the bracket. Both cases contradict the
   chosen orientation. This argument works even if the samples
   are separated by many steps.

Both tests use strict comparisons, retaining the tie at \(r=0\).
The first is active in every mode. The second is added in
<code>arc</code>, <code>wing</code> and the negative-sign run on the
adjoining band.

## Counting the zeros

At a zero of \(v\) we have \(v_s=10u\). The regular cap at the
opposite end has \(u>0,v<0\), since the inward curvatures have
the same sign. Using the monotonicity of \(u/Q\) between zeros, the
successive quadrants of \((u,v)\) are exactly
\[
       (++),\ (-+),\ (--),\ (+-),\ (++),\ (-+),\ (--),\ (+-).
\]
The earliest compatible index at or above the previous index is a
lower bound on the true one. Use zero-based indices and include a
coordinate zero in either adjacent closed quadrant. Running out of
quadrants excludes a match. At index seven, or index at least six
with strict \(u>0\), we are in the last quadrant.

There is also a test for too few zeros. The equation for
\(Y=Q^{1/4}v\) is
\[
       Y_{ss}+\left(\frac{35}2G-\frac52-\frac{35}{16}r^2\right)Y=0.
\]
The potential is less than 15. On an interval between consecutive
zeros, integration by parts followed by the Dirichlet Poincaré
inequality gives length at least \(\pi/\sqrt{15}>.81\).
Start at \(r=32\), where \(v>0\) on a match. Accumulate upper
bounds for elapsed time between samples with definite signs of
\(v\). While each successive gap is below .81, sign changes count
all zeros exactly. If any gap reaches the threshold, permanently
disable this rejection for that box. Upon reaching \(r\le-3\),
a count of at most one excludes order three, even allowing one
extra zero in the current unfinished gap. The [regular cap
bounds](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
exclude any zeros beyond the final sample and before the initial
one in the opposite direction.

## Fixed-angular variations

Write \(g=G(0),\ p=P(0),\ D=K/(2gp),\ w=p+D,\ q=D/w\).
Then \(0<g,q<1,\ 0<w<48\) and \(K=2gq(1-q)w^2\).
The [solver](middle.cpp) tests the tangent
\[
  \delta g=g(1-g)a,\qquad \delta q=q(1-q)b,\qquad
  \delta w=-\tfrac12w((1-g)a+(1-2q)b).
\]
The constants \(a,b\) are the rounded differences from
\((18/59,23/82)\) at the current box center, divided by four.
Every choice annihilates \(dK\).

At the final return use [the ordinary cap derivative
test](../order_two/upper.md#return-and-coverage) with \(u>0,v<0\).
The [earlier test](../order_two/upper_cone.md) applies in the last
quadrant for \(\lambda>0,A>0\). There \(U,V>0\).
For \(A\le0\), the [four decreasing-warp
tests](../order_two/continuation.md#comparison-while-the-warp-decreases)
use the sign of \(U\) and no information about previous lobes.
The [implementation](middle_return.hpp) takes the positive row
when \(\lambda>0\) and the three negative rows for \(\lambda<0\).
In all cases the ratio is \(V/U=-v/u\). A strict derivative
test contradicts a regular variation at the opposite end if the
fixed-angular differential of \(F=I-4\) vanishes.

## Interval cover

Cover all \(128^2\) closed unit squares in \((128g,128q)\).
As in the [order-one calculation](../positive_orders/README.md#3-interval-cover-and-arithmetic)
use 56 starting intervals for
\(z=w-s_1(g-g_0)-s_2(q-q_0)\) per square.
Trial rank bisection at the interface of ranks three and four chooses
the slopes. The clip \(|s_i|\le128\) guarantees coverage independently
of the trial result. Alongside direct interval evaluation of \(K\),
the solver checks its center value plus a mean value enclosure,
using the partial derivatives in these tilted coordinates. The
two estimates only reject boxes disjoint from the required band.

The initialization at \(r=32\) uses degree 12 or 22. The
[divided integrator](../zero_divided.md) uses degree 14 and step
numerator .37. The input guards, tests for escape, numerical
safeguards and rounding assumptions are as in the order-one calculation.
For splitting take the largest of \((1+|s_1|)r_g,(1+|s_2|)r_q,12r_z\)
where the three radii refer to the untilted input box in \(g,q,z\).
Each split checks the parent radius is at least \(2^{-45}\), and
bisects exactly with both endpoints included. An unresolved box at
depth 48 aborts the calculation. An arithmetic failure triggers
subdivision.

## Positive sign on the adjoining band

On \(1/32\le K\le5/128\) the mode called `wing` uses the same
middle-zero orientation with \(\lambda<0\). As at
[order two](../order_two/upper.md#one-sign-suffices),
\(p>g,\ D<2p,\ 8g^2p\le1\) imply \(g<1/2,\ q<2/3\).
Thus a \(64\times86\) rectangle in the same grid suffices. No
flux condition is used in this calculation.

There is an extra comparison for the concave bracket in test 2.
Let \(m\) be a lower bound on the smaller of the two sampled
values of \(G\), and \(B\ge\max(0,2-6m)\). Then
\(r_s\ge-B-r^2/2\) throughout the bracket. From a nonnegative value
of \(r\) the subsequent value after time \(\tau\) is at least
\[
 y(\tau)=-\frac{B\tau}{1-B\tau^2/4},\qquad
 y'+B+y^2/2=-\frac{B^2\tau^2}{4(1-B\tau^2/4)}\le0.
\]
Use an upper bound \(T<1\) on the entire gap and require
\(1-BT^2/4>0\). Since \(y\) decreases in time and in \(B\), a
strict upper bound \(r_b(1-BT^2/4)+BT<0\) excludes the orientation.
Each strict sample \(u>0,v<0\) starts a new gap. The test only
finishes at a strict sample \(u>0,v>0\).

For this sign the [unrestricted cap estimate](../positive_orders/next_cap.md)
applies at \(b\ge4\), with variation weights 12 and 30. The solver
also uses the [nine earlier sections](positive.md#earlier-terminal-sections).
The replay extracts the table directly from [positive.cpp](positive.cpp),
and [positive.py](positive.py) checks its inequalities. The step
numerator here is .42. The guard \(G>-0.4\) at the center of an
advancing box gives a denominator above .839, so the step is
still below .51. The negative sign over the same band is treated
[separately](negative.md).

See the [combined check](connectivity.py) for the parameter cover
and replay commands. In the [middle-zero records](README.md#interval-coverage) checked
by [middle.py](middle.py) each line contains the mode, four integer
limits on the starting square indices (lower inclusive and upper
exclusive for each coordinate), the root and split counts, five leaf
counts (input bounds, escape, node or orientation, return, strict test),
maximum depth and number of sampled states. The five counts sum to
the number of roots plus the number of splits. The recorded terminal
counts describe interval decisions. Several boxes can intersect the same solution arc.

## Completing the band down to 1/128

The [24 trial squares](pilot.txt) use mode <code>arc</code> on
\(1/128\le K\le1/64\). They include difficult cases with small
\(g,q\), and were chosen to assess computation time. The square
\(9\le128g\le10,\ 3\le128q\le4\) exceeded an initial time budget.
A fresh run completed it with 222,052 splits, 40,198 strict tests
and 25,933,768 sampled states. All 24 trials passed. The [corner](corner.txt) and [remaining panels](octave.txt)
now cover all 16,384 starting squares with this same solver mode.
The corner consists of the 1,024 squares satisfying
\(0\le128g,128q\le32\). Its calculations had 15,951,261 terminal
boxes, 2,618,759 strict tests and maximum depth 29. The verifier
requires disjoint square indices across both files. It also checks that
the 24 earlier rows appear verbatim in this partition, with no additional
count for them.

To repeat the trials from PC-3461 use
<code>python3 -B research/detached/order_three/middle.py --pilot --jobs 8</code>.
Add <code>--records-only</code> to check the saved totals alone.
