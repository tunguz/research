# Comparing the two shots across the first zero

Use order two, ordered axes, \(\Lambda=-1,\ c=1\), and free endpoint
slope ratio. Suppose \(0<K\le1/256\) and the [central flux](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
selects the end with positive inward \(W=G_{xxx}/G\). Take this as
the left end, with unit inward slope of \(Q\). Use the
[positive-end coordinates](pos_flux.md)
\[
  g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad w=p+D,\quad q=D/w.
\]
We seek to exclude a joint failure of the angular derivative tests.

## The four remaining squares

The [first sweep from this end](pos_flux.md) and its LOWER
supplement reduce the problem to
\[
  0<g<1/4096,\qquad 50\le128q\le54 .
\]
In particular \(K<1/8192\). Indeed the [integer checks on the surviving
runs](pos_flux.py) give \(K/g<10/29\) there. The larger value
\(1/8192\) is convenient as an exactly representable closed upper
bound in the new integrations. Including zero in a parameter box
does not require the shooting map to be regular at \(K=0\).

The earlier comparison follows the second interior zero of \(W\)
as seen from this end. Some shots spend a long time near \(G=1\)
before that test becomes available. Here we add a variation test on
opposite sides of the **first** interior zero, denoted by \(*\).
It needs no bound on the travel time from one side to the other.

## Triggering the comparison

Write
\[
 dx/ds=\sqrt Q,\qquad Y=(G,A,b,U,V)=
 (G,\sqrt QG_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W).
\]
The variables in the left solver are \(r=-b,\ u=U/\lambda,\ v=-V/\lambda\),
where \(\lambda=G_{xx}(0)<0\). Use the same angular direction at each
axis in its own inward presentation,
\[
  \chi:(\delta g,\delta p,\delta D)=(-g,2p,-D)/16 .
\]
It fixes \(K\) and \(g^2p\). At an interior cut compare fields at
fixed \(Q\), using
\[
  Z=\delta Y+(2\delta\log\sqrt Q/b)\,Y_s,
  \quad M=C_0+\max(0,-V)C_1+(10/b-19/5)C_2 .
\]
Here the variations on the right side of the formula for \(Z\)
use fixed elapsed time. The [extended matrices](../positive_orders/limit_extended.hpp)
act on vectors in the stated left-to-right orientation.

The [solver](pos_flux.cpp) accepts the new test only after both of
the following steps in a single integration.

1. Before \(*\), at a cut \(L\), it verifies
   \[
     G_L>.65,\quad b_L>2.35,\quad
     0<A_L<.17,\quad 0<U_L<.14,\quad V_L>0,
     \qquad Z_L^\top M_L Z_L>0 .
   \]
   It uses the [same quadratic evaluation](axis_quad.hpp) as the
   negative-end argument.
2. At this or a later sample still before \(*\), it verifies
   \(G>.82,\ b>1.9\).

Both steps require strict \(v>0\) with the accumulated
[angular displacement test](pos_flux.md) below \(3.14\). It follows
inductively that neither sample can be after an unsampled pair of zeros.
Each bisection starts the test again on the child.

Since \(G_{xxx}=GW>0\) before the first zero, \(G_{xx}\) and \(G_x\)
stay strictly positive from \(L\) to \(*\). Hence \(A_*>0\) and
\(G_*>.82\). Starting at the second sample, \(b\) stays positive
and above \(1.9\) up to the node. To see this use
\(a=A/G>0,\ z=(\log(GP))_s\). While \(b>0\) the
[energy identity](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
gives
\[
  (1.9)^2/4 < 6(.82)-4 < 6G-4
  < -b(a+z)-a^2+az-z^2
  \le b^2/4-3ba/2-3a^2/4 \le b^2/4 .
\]
Thus \(b\) cannot fall to the threshold for the
[opposite-end test](neg_low_first.md). That test supplies a cut \(R\)
between the first and second zeros with
\[
  G_R>.82,\quad 2.35<b_R<2.83,\quad -2<V_R<0,\qquad
                    Z_R^\top M_R Z_R<0 .
\]

## Why the signs are incompatible

On a joint failure the [cap rank argument](bridge.md#why-the-alternative-suffices-for-a-paired-test)
identifies the two variations up to a nonzero constant in the
common orientation. Both preserve the opposite slope to first
order in the corresponding normalization. The comparison at fixed
\(Q\) removes time shifts.

On \([L,R]\) there is exactly one zero, with \(V>0\) on the left
and \(V<0\) on the right. Consequently \(G_{xx}\) increases and
then decreases, and \(G_x\) can change sign at most once, from
positive to negative. These are precisely the hypotheses used in
the [bounds between the cuts](../positive_orders/positive_end.md#geometry-between-the-cuts)
for the extended test. Those estimates use the equations and cut
bounds on this segment alone. In particular \(2.35\le b\le2.83\).
There is no need to assume a sign for \(U_R\), since \(L\) strictly
precedes the node. The further zero beyond \(R\) does not enter
these estimates.

With \(y=-\log Q\), the [extended quadratic inequality](../positive_orders/limit_cone.md#propagating-the-quadratic-form)
shows that
\[
                 e^{-2y/5} Z^\top M Z
\]
is strictly increasing as \(y\) increases along the nonzero
variation. It is continuous at \(*\). The value at \(L\) is strictly
positive and the value at \(R\) strictly negative, a contradiction.
This proves the first-zero test independently of the time between
the two samples. The second-zero comparison and the single-ended
tests from [the earlier calculation](pos_flux.md) remain available.

## Coverage

Use unit squares in \((8192g,2048q)\) and 56 closed intervals in the
tilted coordinate on every square. The translation of that coordinate
is at most \(128(1/16384+1/4096)<1\), so the same intervals cover
\(0<w<48\). The trial tilt uses the two finite differences at distance
\(g_0/4\) from the square center. Trial estimates serve only to choose
coordinates. The step numerator is \(7/32\) on the first row and
\(19/64\) on the second. The step shortening at the moving node,
degree-22 initialization, scaled basis, cap tests and exact dyadic
bisections follow the AB mode of the positive-flux calculation.
Split the largest of \(1.5r_g, (.09375+128r_q)r_q,4r_z\), where
\(r_g,r_q,r_z\) are the three radii. The depth bound is 72 and
every split checks its radius before halving.

All 128 rectangles passed. The 7,202,454 terminal boxes include
84,311 first-zero comparisons and 2,409,921 second-zero comparisons.
The largest depth reached was 34. The totals count interval
decisions. A single decision can apply to many geometries.

The [records](pinch.txt) begin with counts of first- and second-node
derivative tests. Both are included in the strict-test total in the
ordinary positive-flux row that follows. The [driver](pinch.py)
checks the exact subdivision of the LOWER complement. The
[negative-end check](axis.py) includes the verification of the
extended matrices. Use the complete [reproduction guide](README.md).
These are computer-assisted results outside Lean.

