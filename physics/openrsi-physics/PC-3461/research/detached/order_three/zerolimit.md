# Two tests from the opposite axis at order three

Take an order-three match with positive inward \(W=G_{xxx}/G\) on
the left. The three simple zeros and reversal imply the same inward
sign on the right. Assume \(0<K\le1/256\). We use the notation and
equations of [the high-warp test](tail_pinch.md). In particular
\[
 A=G_s,\quad r=Q_x/\sqrt Q,\quad U=QG_{xx},\quad
 V=Q^{3/2}W,\quad H=GP,\quad a=A/G,\quad L=H/G^2,
 \quad t=(\log(GH))_s .
\]
Here \(dx/ds=\sqrt Q\), and the signs of \(A,r,V,t\) reverse at
the change of orientation. In an inward integration \(u=U/\lambda\),
\(v=-V/\lambda\), with negative initial curvature \(\lambda\).

We obtain two sufficient tests.

1. A sample strictly before the **first** left mode zero with
   \[
      G>.80,\qquad r<-1.77,\qquad A,U,V>0,\qquad GH<1/64
   \]
   is impossible.
2. On the positive lobe between the **second and third** left zeros,
   suppose a cut satisfies
   \[
      G>.65,\quad r<-2.35,\quad 0<A<.17,\quad
      0<U<.14,\quad Z^\top M Z>0
   \]
   with the extended [fixed-\(Q\) form](../positive_orders/limit_cone.md).
   If at this or a later sample on that lobe \(G>.80,\ r<-1.90\),
   the angular differential is nonzero.

In both cases \(G_{xxx}>0\) until the next node, so \(G_x,G_{xx}\)
stay positive. Also \(r<-1.77\) persists from the high sample to
the node. Indeed, at equality the [energy](tail_pinch.md) gives
\[
  6G-4 < (r+3a)t-t^2-3a^2
       \le r^2/4+3ra/2-3a^2/4 < .80 ,
\]
which is impossible. Thus \(t<0\) along this part by the energy
in its original form \(rt-a^2+az-z^2\), where \(z=H_s/H\).
Reverse at the other axis. The corresponding node is a target with
\[
               G>.80,\qquad r>1.77,\qquad A<0 .               \tag{1}
\]
For test 1 it is the third reverse node and \(GH<1/64\) there.
For test 2 it is the first reverse node.

## Common reverse exclusions

In right inward variables, (1) forces \(t>0\) at the target by
energy and therefore at all earlier points by concavity of \(\log(GH)\)
in \(x\). In particular \(G\ge2/3\) requires \(r>0\).
The argument in [tail_pinch.md](tail_pinch.md) also gives \(r>-2\).
In test 1 the bound \(GH<1/64\) holds throughout this preceding interval.

In the final positive lobe before the target, \(G_{xxx}>0\).
If \(U\ge0\) now, \(G_x\) is increasing until the target, where
it is negative. If \(A<0\) now, convexity of \(G_x\) puts it
below a negative chord. Either condition gives \(G>.80, A<0\)
through to the target. Then \(r<1.77,\ r_s<0\) is impossible since
at a zero of \(r_s\) we have \(r_{ss}=6A<0\).
In test 1, between the first and second reverse nodes, \(U\le0\)
and \(A<0\) give the same monotonic decrease of \(G\) up to
the third node. Indeed \(G_x\) decreases up to node two and is
convex from there to node three.

## Descent barriers for test 1

Assume (1) and \(GH<1/64\) at the target. We exclude two more
configurations before it, each with \(r<3\) at the sample.

* \(.72<G<.80,\ A\le0\).
* Before the first reverse zero, \(G>.955,\ A>0,\ r-3a>0\).

The bound \(r<3\) persists since \(r_s=6G-2-r^2/2\).
For the first exclusion, \(a_s=2G-2+L-ra/2\) is strictly
negative at \(a=0\) throughout \(.72\le G\le.955\), as
\(L<1/(64G^3)\). Thus any later recovery would first pass
down through \(G=.72\). For the second exclusion consider a
first descent through \(G=.955\), if it happens.

For either descent put \(d=-a\) and start at the indicated level
with \(d\ge0\). Use piecewise linear upper and lower barriers
\(r\le R(G),\ d\ge f(G)\), initially \(R=3, f=0\), until
\(d=.8\) or the target. The [checker](zerolimit.py) uses steps of
length \(1/n=1/4000\) in decreasing \(G\). On a step from \(g\)
to \(l=g-1/n\), let the successive pairs be \((R,u),(R',v)\)
with \(0<R'<R\) and \(0\le u<v\). Direct rational inequalities give
\[
 6g-2-(R')^2/2+.8gn(R-R')<0,\qquad
 2-2g-1/(64l^3)-Rv/2-ngv(v-u)>0.
\]
These are respectively upper and lower bounds on the derivatives
of \(r-R(G)\) and \(d-f(G)\) at contact, using \(G_s=-Gd\) and
\(d_s=2-2G-L-rd/2\). They justify the barriers by first contact
including one-sided derivatives at vertices. The next segment
cannot reverse or stop in its interior since \(f>0\) there.

The polygons reach \(f\ge.8\) at \(G=1089/4000\) and
\(1167/4000\) respectively. A point with \(d=.8\) must have
\(G<.362\), since \(t>0, r<3\) give
\(6G-4<.6^2/4-3(.8)^2\). In every panel intersecting
\(G<.362\) we verify \(R<2.4\). Also \(G>.26\), so
\(G-r/10>.02\). The [steep descent test](zerovalley.md#a-steep-descent)
therefore forbids any later target. This proves the first exclusion.
It also means that after crossing .955 in the second exclusion
we must stay above .80 until the target, since otherwise we
could never recover.

To finish that second exclusion, \(X=r-3a\) stays positive while
\(G\ge.955\), by \(X_s=4-3L-rX/2\). At the first reverse node
\(U>0\). If the node is still in the initial high region and
\(a>0\), the energy gives \(3r^2>24G-16\), hence \(r>1.5\).
Thus
\[
 .018>L=2(1-G)+a(r-a)+U/G>a .
\]
Until the first descent through .955, \(a<.02\) persists after this
node. At equality the energy gives
\(r^2\ge24G-16-6ra+3a^2>6.5\), so \(a_s<0\).
Consequently the [mode potential](middle.md#counting-the-zeros)
\[
  \mathcal V=35G/2-5/2-35r^2/16
     \le 32.5-35G+(35/16)6ra
\]
is strictly negative there, since \(32.5-35(.955)+(35/16)(.36)<0\).

On the descent from .955 down to .80 the energy implies
\(r\ge3d+\sqrt{24G-16+12d^2}\). For each such step the checker
verifies
\[
  (3u+\sqrt{24l-16+12u^2})^2>8g-8/7
\]
by rational squaring with a sign check. This again gives
\(\mathcal V<0\). Thus regardless of which part contains the
first node, the potential is negative between the first and
second nodes. Integration against the nonzero mode contradicts
its two zeros. This proves the second exclusion.

The [third-node reverse sweep](zerolimit_rev.cpp) also applies the
[low-valley table](zerovalley.md) and the cap exclusion
\(r\le-9/8,\ 9G<1+r^2\) from [tail_pinch.md](tail_pinch.md).
All boxes are excluded, proving test 1.

## The first reverse node and test 2

The [first-node reverse sweep](zerolimit.cpp) either excludes the
target or finds a right cut strictly before it with
\[
       G>.80,\quad 2.35<r<2.83,\quad 0<V<2,\quad Z^\top M Z<0 .
\]
The corrected right variation is converted to the common orientation
by reversing the signs of the \(A,b,V\) components, with \(b=-r\)
in each inbound chart. Both ends use the unit-slope variation
\((\delta g,\delta p,\delta D)=(-g,2p,-D)/16\) and correction
\(Z=\delta Y+2\delta(\log\sqrt Q)Y_s/b\).

Between the two cuts there is exactly one node. This is all that
the [geometry between the cuts](../positive_orders/positive_end.md#geometry-between-the-cuts)
and [extended bounds](../positive_orders/positive_end.md#extended-bounds)
require of the node count. We use \(G_R>.80\) instead of .82.
Indeed the geometry argument with \(B=2.35\) requires only
\(G_R>(B^2+4)/12=.7935416\ldots\). We still have
\(G\ge.65,\ 2.35\le b\le2.83\) and the ensuing extended
bounds use just these estimates and the other cut conditions.
The separate flux-selection argument using .82 is unnecessary, since
the node orders the cuts. The [fixed-\(Q\) comparison](../positive_orders/limit_cone.md)
now excludes a vanishing angular differential by the opposite
strict signs. This uses the cap rank argument at the two physical
axes, irrespective of the number of earlier nodes.

## Coverage and replay

In both sweeps, \(g=G(0),\ p=P(0),\ D=K/(2gp),\ w=p+D,\ q=D/w\).
The negative initial curvature \(D-2(1-g)(p-g)<0\) implies
\(p>g, q<2/3\), hence \(g<1/2\) from \(8g^2p\le1\).
The axis bound \(g/2+3p/16+D/48\le1\) gives \(w<48\).
The tables cover the whole closed \(64\times86\) grid in
\((128g,128q)\) with 56 intervals in \(w\) per square covering
\([-1,49]\), without a positive lower cutoff on \(K\).
The initial series through degree 22 and the integration with the
logarithmic variation use the [divided solver](../zero_divided.md).
The initial section \(r=32\) precedes the first node. Strict signs
of \(v\) separated by less than .81 in elapsed time identify the
exact number of nodes by [zero spacing](middle.md#counting-the-zeros).
The first-node sweep uses .80. The universal bounds
\(0<G<1,\ H>0,\ 8GH\le1\) are valid independently of the count.
An unresolved evaluation triggers exact bisection, retaining both
endpoints. A depth limit aborts a run with unresolved boxes.

| Reverse target | Leaves | States | Quadratic cuts | Maximum depth |
|---|---:|---:|---:|---:|
| [First node](zerolimit.txt) | 375,001 | 4,400,811 | 39,600 | 17 |
| [Third node](zerolimit_rev.txt) | 342,788 | 2,709,994 | 0 | 23 |

Run from PC-3461 with Python assertions enabled, SymPy and C++20 Clang.

~~~sh
python3 -B research/detached/order_three/zerolimit.py --jobs 2
python3 -B research/detached/order_three/zerolimit_patch.py
~~~

The first command checks both rational comparisons, the extended
matrix, the low-valley bounds and replays the two sweeps.
Use \(\texttt{--records-only}\) to skip the C++ runs.
The second command replays a single dyadic tilted box within
\((i,j)=(0,78)\) using the [existing edge tests](flux.md).
The same column and initial box give an unresolved result after
91 states without [test 2](zerolimit_gate.hpp), and a strict
quadratic comparison after 73 states with it. This is an example
of the test, with no claim to cover an entire forward square.
These computer-assisted arguments are outside Lean.
