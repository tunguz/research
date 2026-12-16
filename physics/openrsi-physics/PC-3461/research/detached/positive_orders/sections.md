# Order one, positive sign, down to every positive angular level

15 December 2026 · Negative cosmological constant · Ordered axes

Use \(\Lambda=-1,\ c=1\), the positive angular constant \(K\) and the
unit inward slope at the shooting end. The order counts interior
zeros of \(W=G'''/G\), and the sign is the sign of inward \(W\) at
the first axis. Both inward signs agree at order one.

**Computer-assisted theorem.** For each
\[
               0<K<K_1=371469/9653618
\]
the positive non-affine order-one profiles form exactly one open
arc. Its two ends in the completion are the affine resonances
at that same \(K\). There are no positive profiles at or above
\(K_1\). Consequently the full positive locus is connected and its
closure meets Kerr. With the [negative-sign theorem](negative.md),
this gives the complete **angular** diagram at order one.

The new part is \(0<K\le 1/1024\). The construction compares two
variations across a segment of uncontrolled length. No positive
lower bound for \(K\) or the smaller axis slope enters the proof.
These results use interval computations and analytic arguments
outside Lean. The endpoint slope ratio is free.

## 1. Two necessary conditions on a hypothetical exception

Use the analytic [divided shot](../../../UNIFORM_SHOT.md)
\(F=I-2\). Suppose there is a non-affine match in the new range
where neither presentation has \(dF|_{\ker dK}\ne0\).
It suffices to rule this out by the
[one-end argument](../README.md#only-one-end-needs-to-pass-the-test).
In the coordinates
\[
      g=G(0),\quad p=P(0),\quad D=K/(2gp),\qquad
      w=p+D,\quad q=D/w
\]
we have \(K=2gq(1-q)w^2\). At either end
\(\lambda=G_{xx}(0)=D-2(1-g)(p-g)<0\).
The axis bounds give \(0<g<1/2,\ 0<q<2/3,\ 0<w<48\).
The [two preliminary sweeps](next_sweeps.md) imply the following.

* At the end selected by the central flux we must have
  \(0<128g<1,\ 44<128q<58\). Call this the left end.
* At the end with inward \(G_x\le0\) at the unique zero of \(W\),
  we must have \(0<128g<4,\ 0<128q<1\). Call this the right end.

Each selection is possible independently, including ties.
The disjoint \(q\) intervals force the two choices to be opposite
ends of the **same** solution. This observation lets the second
calculation use information about the first one.

## 2. Cuts reached from opposite directions

Use the common orientation from left to right and set
\[
 dx/ds=\sqrt Q,\quad
 Y=(G,A,b,U,V)=(G,\sqrt Q G_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W).
\]
For each incoming shot separately compute the variation
\[
    \chi:\quad(\delta g,\delta q,\delta w)
                =(-g,-3q(1-q),(2-3q)w)/16 .
\]
This fixes the initial slope, \(K\) and \(g^2p\). At a cut, write
\(Z\) for the variation of \(Y\) at fixed \(Q\). Define
\[
 M=C_0+\max(0,-V)C_1+(10/b-19/5)C_2,\qquad
                 B(Z)=Z^\top M Z,
\]
using only the [extended matrices](limit_extended.hpp).

**First shoot from the right.** The [right cover](sections_right.txt)
ensures either rejection, a [regular cap derivative](next_cap.md)
at the opposite end, or a cut with
\[
  G_R>.85,\quad 2.40<b_R<2.83,\quad U_R<0,\quad -2<V_R<0,
                       \qquad B(Z_R)<0 .
\]
Subscripts here label interior cuts. The right integration initially
uses its own inward orientation. The change to the common one
negates coordinates 2, 3 and 5 of both state and variation.
For the hypothetical exception only the cut is possible.

**Now shoot from the left.** The [left cover](sections_left.txt)
uses the existence of this right cut. In particular it may apply
the [two early exclusions](positive_end.md#relaxed-left-cut).
It gives rejection, a regular cap derivative, or a cut with
\[
 G_L>.65,\quad b_L>2.35,\quad 0<A_L<.17,\quad
              0<U_L<.14,\qquad B(Z_L)>0.
\]
Again only the cut is possible. Its location relative to the
zero of \(W\) is unrestricted. As \(U_L>0\) and
\(U_R,V_R<0\), the last zero of \(G_{xx}\) lies strictly between
the cuts. Thus their order is fixed without computing a return time.

## 3. Why these signs are impossible

At a hypothetical exception the [two-cap rank identities](positive_end.md#the-same-infinitesimal-field-from-both-ends)
show that \(\chi_L\) is regular at the right end to first order.
There it preserves the inward slope, \(K\) and \(g_R^2p_R\)
with \(g_R,p_R\) now the right **axis** jets. Hence its field,
at fixed \(Q\), agrees with a nonzero multiple of the field from
\(\chi_R\). This is where vanishing of the whole fixed-\(K\)
differential is used.

The [scalar bounds](positive_end.md#relaxed-left-cut) give \(b>0\)
throughout the segment. Put \(y=-\log Q\), so \(y_s=b\).
The [extended form calculation](limit_cone.md#exact-verification)
checks 160 rational matrix inequalities giving
\[
      \frac{d}{dy}\big(e^{-2y/5}Z^\top M Z\big)>0
\]
for every nonzero variational field on the smooth pieces. The
quadratic expression is continuous across any zero of \(V\).
Starting at the left cut with positive value, it cannot be
negative at the right cut. Rescaling the right field multiplies
the form by a positive square. This contradicts the two strict
signs above and proves the required angular regularity.

## 4. From regularity to the full positive arc

Adjoin just the two affine marks at each positive level below
resonance to the positive sign. At each mark the local coordinates
\((K,\lambda)\) from [tilted bifurcation](../../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
give a smooth boundary \(\lambda=0\), with \(\lambda\le0\) on
this side. At every interior point the one-end criterion gives
a smooth surface and submersion to \(K\), using analytic reversal
to transfer between presentations.

For arbitrary \(0<a<1/1024\) the completed side over
\([a,1/1024]\) is [compact](../../../COMPACTNESS.md). Lift the unit
vector in the level coordinate tangent to the two marks, using
a partition of unity as in the [upper-band argument](README.md#4-from-the-local-test-to-the-fiber).
The flow transports the known closed interval at \(1/1024\)
to every level in the band, preserving its endpoints. Removing
them gives one open arc throughout. The intervals in \(K\)
exhaust the new range with a common upper fiber. The earlier
[upper diagram](README.md) gives the rest. In particular the
positive side with the marks removed is connected, and each
member can approach Kerr at its own fixed level. There is no
compactness or regularity assertion about a profile at \(K=0\).

## 5. Interval calculation and reproduction

The [implementation](sections.cpp) uses the [tilted boxes](README.md#3-interval-cover-and-arithmetic)
and the divided [degree-22 initial series including log scale](../zero_faces.md).
Each square is closed. In \(w=z+\alpha(g-g_c)+\eta(q-q_c)\),
use the earlier left choice \(|\alpha|,|\eta|\le128\) on the
mesh of side \(1/128\). For the right mesh of side \(1/1024\)
fix \((\alpha,\eta)=(-5,-25)\). These constants affect running
time. Both displacements are at most one, so \(-1\le z\le49\)
suffices. On the left use the 56 earlier intervals. On the right
use \([-1,0]\), 128 intervals of width \(1/32\) through 4,
then \([4,16]\) and \([16,49]\). Up to 41 dyadic bisections keep
all untransformed centers and endpoints exact in binary64. Each
bisection retains both endpoints and checks their identities.

Use the [degree-14 interval flow](../zero_divided.md#dividing-through-the-affine-locus)
with step numerator .334, covered by the earlier .42 bound.
Accumulate \(l=\delta\log\sqrt Q\) using \(l_s=\delta r/2\),
\(r=-b\) in the inward shot. The divided mode variables give
\(U=\lambda u, V=-\lambda v\) with both product rules for
variations. At the cut the code applies
\(Z=\delta Y+2lY_s/b\) before any reversal. For an interval
containing both signs of \(-V\), the same interval contains its
positive part. Each matrix is evaluated by expanding the quadratic
form about the interval center. Strict interval comparisons with
rounded thresholds imply the corresponding rational inequalities,
as checked by the verifier.

The four sweeps give the following totals. Each terminal box counts
once in its own sweep.
Different sweeps can represent the same solution.

| Sweep | Terminal boxes | Direct derivative tests | Interior cuts |
|---|---:|---:|---:|
| [Flux selection](next_flux.txt) | 3,450,639 | 149,269 | 0 |
| [Node selection](next_node.txt) | 4,104,934 | 678,744 | 0 |
| [Remaining right shots](sections_right.txt) | 4,799,060 | 1,841,854 | 44,110 |
| [Remaining left shots](sections_left.txt) | 841,604 | 0 | 58,984 |
| Total | 13,196,237 | 2,669,867 | 103,094 |

The first 14 columns of a section record have the
[earlier meanings](README.md#6-reproduction-and-scope). The last
column counts cuts included in the successful tangent column.
Every other accepted leaf contradicts a necessary condition or
passes the direct derivative test. No cut is asserted to contain
an actual solution. A failure of arithmetic, a failed strict test
or an inconclusive trajectory causes further subdivision or a
failed run.

~~~sh
python3 -B research/detached/positive_orders/next_verify.py --jobs 8
python3 -B research/detached/positive_orders/verify_sections.py --jobs 8
~~~

Both drivers support <code>--records-only</code> for checking the
analytic constants and saved tilings without repeating the adaptive
integrations. The [section driver](verify_sections.py) also checks
the matrix coefficients directly from the header. With both sections
selected it verifies that the residual squares of each preliminary
sweep are exactly covered and that the two remaining closed \(q\)
intervals are disjoint. The
[earlier bands](README.md#6-reproduction-and-scope) have their own
replay commands.
