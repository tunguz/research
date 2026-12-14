# Smaller volumes with \(S\ge2\) and \(P\le2/9\)

Use the [jet notation and stable half-lines](FAR_X.md) with
\(1/3<m<1/2,\ z=3m-1,\ 0<K<32/729,\ A=2m^3(1-m)\).
In particular
\[
 B=g^2P,\qquad D=K/(2gP),\qquad
 t=B/A,\qquad S=t/t_D,\qquad
 t_D=(1-2m)^2(1-m)/(2m^3).
\]

**Computer-assisted theorem.** On the nonconstant regular stable
section, at every such angular constant,
\[
 P\le2/9,\quad S\ge2,\quad t\ge2^{-20}
 \quad\Longrightarrow\quad
 \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\ne0 .
\]
This includes \(X\ge3/2,\ S\ge2,\ V\le27z\) by
\(2m(1-m)\le1/2\) and \(e^{27z}<e^{27/2}<2^{20}\).
The calculation is outside Lean.

## 1. A smaller closed band

By [the previous calculation](FAR_X.md), assume
\(2^{-20}\le t\le2^{-16}\) and \(V\ge14z\).
Take \(m_0=511/1024\). Since \(2t_D(m_0)>2^{-16}\),
we have \(m\ge m_0\). Apply
[the same jet bounds](FAR_X.md#1-reduction) using
\(2^{-20}>81/2^{32}>2^{-48}\), obtaining
\[
 \begin{gathered}
 K\le K(m_0)<.000488,\qquad
 B_0=.000000118<A(m_0)2^{-20}\le B\le2^{-19}<.00000191,\\
 PD^2=4A^2/S\le2A^2\le1/32,\qquad D/g\le512,\qquad D<4,\\
 0<g<1/2,\qquad P>4B_0>.00000047.
 \end{gathered}
\]
The [driver](micro_x.py) checks these margins as in the parent
proof, including an allowance of \(2^{-50}\) on the new nondyadic
cutoffs. The exponential bound uses the upper Taylor estimate
at \(27/8\) raised to the fourth power.

Take \(0\le n<8,\ 0\le i,j<32\) and the closed boxes
\[
 (P,g,D)\in[n,n+1]/32\times[i,i+1]/64\times[j,j+1]/8.
\]
Apply the [parent screens and subdivisions](FAR_X.md#2-grid-and-tests)
using the new \(K,B,D/g\) bounds above, with the same
\(PD^2\le1/32\). The driver checks the integer screens against
rational bounds and verifies the partition into \(4\times2\times2\)
children per replaced parent.

| Level | Boxes | Terminal tiles | Replaced by children |
|---|---:|---:|---:|
| Low0 | 1,061 | 926 | 135 |
| Low1 | 2,160 | 1,934 | 226 |
| Low2 | 3,616 | 3,586 | 30 |
| Low3 | 480 | 478 | 2 |
| Low4 | 32 | 32 | 0 |

## 2. The small \(P,D\) corner

For \(0\le P\le1/128,\ 0\le D\le1/16,\ 0\le g\le1/2\)
use the [fine scalar solver](RATIO_FLOW.md#1-how-the-closed-covers-meet)
with \(t\le.001303\) in place of the previous ratio cut. These
parameters form one initial tile with executable arguments \(1,0\).
There is no stable shot here. To explain the extra test,
write \(\xi\) for the inward coordinate and put
\[
   R=\frac{Q_\xi}{2\sqrt{2Q}},\qquad
   d\tau=\sqrt{2/Q}\,d\xi .
\]
Since \(Q_{\xi\xi}=6G-2\) and \(0<G<1\) on such a half-line,
\[
       \frac{dR}{d\tau}=(3G-1)/2-R^2<1-R^2 .
\]
An interior cut with \(Q_\xi<0,\ Q_\xi^2>8Q\) forces \(R<-1\)
and precludes convergence to the positive limit of \(R\).
All [finite scalar steps](FLOOR.md#2-a-polynomial-flow-from-the-first-cut)
are polynomial in \(Q,Q_\xi,G,G_\xi,G_{\xi\xi},QG_{\xi\xi\xi}/G\).
They use no division by \(G\), so a negative lower interval
endpoint for \(G\) no longer forces a restart. The actual stable
shot being tested has \(G>0\). This change retains the enclosed
equations, volume tests and strict exclusion when the entire
interval lies below zero.

The scalar run used 1,159 nodes, 1,054 axis attempts and 9,812
trial steps. Its leaves consist of 476 flow exclusions and 104
input cuts. Maximum depth was 14.

## 3. Projected derivative calculations

Use the Lower solver of [the preceding grid](FAR_X.md#2-grid-and-tests)
with bracket \([m_0,1/2]\) and the new cutoffs in §1, including
\(PD^2\le 2A^2\), \(P\le.223\) and both exact dyadic \(t\) bounds.
Require lower endpoints \(t>.0000005,\ P>.0000002,\ g>0\)
before evaluating the logarithm, subdividing as needed.
Retain the local log-volume allowance 10 by the same
two-logarithm test. The splitting budgets for levels 0–4 are
1,800, 5,200, 18,000, 120,000 and 150,000. Exhaustion fails the tile.

On levels 0 and 1 take the regular series with \(N=24\) at
\(\xi=3/8\). Starting on level 2 apply the exclusion in §2
when \(\sup P<1/128\) and \(\sup D<1/16\). Raise the
unsheared \(P\) split-priority threshold from 0 to .0000002.
Use \(N=28\) at \(\xi=1/2\) on levels 2 and 3 with the
[adjoint startup](adjoint_start.cpp), using the
[adjoint identities and tail bounds](AXIS_ADJOINT.md).
Set \(b=G^2 L\) for this series. Each coefficient path uses fewer
than 200 signed operations, with at most 31 products per
coefficient in the new
recurrence \(b'''=-Wb\) and 34 terms per series sum. The
positive residual sums have at most \(31\cdot34\) pairs and
fewer than 4096 operations on a path before widening.
Thus the parent \(2^{-44}\) signed and \(1+2^{-38}\)
nonnegative allowances and underflow guards suffice, as in
[the companion calculation](SIDE_X.md#3-interval-tests).
All flow and cone tests after startup are those of the
Lower solver.

Level 4 uses the same adjoint method with \(N=30\) at
\(\xi=9/16\). The arithmetic bounds above include this order.
Using \(r_g,r_D\) for the radii of \(g,D\) and \(r_u\)
for the current radius of the possibly sheared \(P\) coordinate,
replace a preference for splitting \(D\) by one for \(g\) if
\(r_D<r_g/4\). Do the same for a preference for splitting \(u\)
when \(r_u<r_g/64\). This changes only the order of closed
bisections.

## 4. Replay

Use Python 3 with assertions enabled and Clang C++20 under the
[previous arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first command checks source digests and repeats the scalar
and projected tests. The second verifies the margins, coverage
and [record counts](micro_x_tiles.txt) without integration.

~~~sh
python3 -B micro_x.py --jobs 8
python3 -B micro_x.py --audit micro_x_tiles.txt
~~~

The first row of the record is the scalar tile of §2.
All remaining rows give the following projected tests.

| Level | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Low0 | 926 | 114,750 | 60,078 | 907,913 | 1,013 | 33,294 | 23,531 | 24 |
| Low1 | 1,934 | 1,596,042 | 966,092 | 11,098,493 | 1,586 | 552,452 | 244,950 | 32 |
| Low2 | 3,586 | 3,315,048 | 2,638,372 | 62,779,519 | 89,294 | 1,094,026 | 475,997 | 26 |
| Low3 | 478 | 4,095,324 | 3,711,232 | 158,627,312 | 576,118 | 1,092,275 | 379,508 | 28 |
| Low4 | 32 | 87,380 | 76,488 | 3,004,423 | 7,367 | 25,447 | 10,892 | 14 |
| Total | 6,956 | 9,208,544 | 7,452,262 | 236,417,660 | 675,378 | 2,797,494 | 1,134,878 | 32 |

Every leaf either failed a necessary condition or passed the
projected tangent test.
