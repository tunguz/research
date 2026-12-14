# Positive directions at every angular constant

Use the ordered axes, unit inward slope and nonconstant regular
stable half-lines in [the volume proof](DOUBLE_WEDGE.md). Write
\[
\begin{gathered}
 1/3<m<1/2,\quad K=8m^3(1-m)^2(1-2m),\qquad A=2m^3(1-m),\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad B=g^2P,\quad U=\log B,\\
 h=-\tfrac12\log P,\quad t=B/A,\quad V=-\log t,\qquad
 c=\log(\widehat g/g)/V .
\end{gathered}
\]
Here \(\widehat g\) is the affine jet with the same \(K,B\).

**Computer-assisted theorem.** For every \(0<K<32/729\) and
every \(c>0\) there is exactly one such limiting shot. At that shot
\[
 \boxed{\qquad \Phi_U+(h'_{\rm aff}+c)\Phi_h\ne0 .\qquad}
\]
Consequently \(B^J_+(K)=0\) throughout the angular interval, with
the [sign convention for inward \(W_L\)](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
The proof is outside Lean. Its conclusion concerns the limiting section.

## 1. Only a large initial P needs testing

Suppose a positive stationary point exists. The
[volume cut](VOLUME_CUT.md), the
[separation of signs](DOUBLE_WEDGE.md#2-separating-the-two-signs)
and the [vertex exclusion](VERTEX_FLOW.md) require
\[
 \begin{gathered}
 0<c<1/4,\qquad m>639/1280>509/1024,\qquad K<3/8192,\\
 t<2^{-13},\quad B<2^{-16},\quad 2/9<P<11/4,\quad
 D<1/16,\quad g+D>2^{-24}.
 \end{gathered}
\]
In particular \(g<1/64\). If \(P\le13/8\), then \(D<1/128\)
by the [axis calculation](AXIS_ZERO_G.md). The
[scalar jet solver](JET_SEPARATION.md#2-closed-scalar-covers)
excludes the entire closed box
\[
 (P,D,g)\in[0,13/8]\times[0,1/128]\times[0,1/64].
\]
The [scalar replay](plus_scalar_replay.txt) uses the unchanged solver
with arguments \(2,0,208,1,0\), without either optional input cut.
All 32,127 leaves give a trajectory exclusion. There are 64,253
nodes, 64,250 axis attempts and 1,542,735 trial steps, with depth
at most 19.

It remains to consider \(P>13/8\). Thus \(g<1/300\).
Also \(\widehat g^3\le B<2^{-16}\), so \(\widehat g<1/40\).

## 2. A uniformly bounded variation

From the [fixed-direction identities](ALL_D.md#1-the-projection-in-jet-coordinates),
\[
 T=\frac{2g(1-\widehat g)}{D+2g(1-\widehat g)},\qquad
 \chi=\frac{2-T}{3+\widehat g(1-T)/(1-\widehat g)},\qquad
 \sigma=\chi+c .
\]
For \(\dot U=1,\ \dot K=\dot c=0\) we have
\[
 \dot{\log g}=\sigma,\qquad \dot{\log P}=1-2\sigma,\qquad
 \dot{\log D}=\sigma-1 .
\]
We claim
\[
                 1/2+1/70<\sigma<1 .                         \tag{1}
\]
The upper bound follows from \(\chi\le2/3,\ c<1/4\).
For the lower bound put \(q=D/g\). We use
\[
 \begin{aligned}
   3Vc &=\log\frac{P}{g+D/[2(1-\widehat g)]},\\
   6V(c-1/6)&=\log\frac{P^3}{A(1+q/[2(1-\widehat g)])^2}.
 \end{aligned}
\]

* If \(q\ge4\), then \(T\le1/3\), so
  \(\chi\ge(2-1/3)/(3+1/39)>1/2+1/70\).
* For \(1/2\le q\le4\) the second logarithm is positive since
  \(8(13/8)^3/(1+80/39)^2>1\). We have \(T\le4/5\), giving
  \(\sigma>(2-4/5)/(3+1/39)+1/6>1/2+1/70\).
* For \(q\le1/2\) that logarithm exceeds 3 since
  \(8(13/8)^3/(1+10/39)^2>e^3\). Now \(g>2^{-25}\)
  by the lower bound on \(g+D\), so \(V<50\log 2<35\).
  As \(\chi\ge1/3\), we obtain
  \(\sigma>1/2+3/(6\cdot35)\).

Scale the variation by \(\alpha=1/(2\sigma-1)\in(1,35)\). Then
\[
 \Delta P=-P,\qquad \Delta g=(1+\alpha)g/2,\qquad
 \Delta D=(1-\alpha)D/2.                                    \tag{2}
\]
All three velocities stay bounded as either small jet tends to
zero. In particular the large jet has a fixed sign of variation.

## 3. Radial coordinate and finite cover

Use \(r=D+27g/64\). The coefficient is dyadic and was chosen to
reduce the dependence of the growing volume mode on the remaining
coordinate \(g\). The proof only uses the exact linear change
\[
 D=r-27g/64,\quad \Delta r=\Delta D+27\Delta g/64,\qquad
 2^{-26}<r<1/8,\quad 0<g<(64/27)r .
\]
The radial bounds follow from §1. Take \(13\le n\le21\),
\(4\le j\le26\), \(0\le i\le2\), and \(d=2^{-j}\). Use the
closed boxes
\[
          P\in[n,n+1]/8,\qquad g\in[2i,2i+2]d,\qquad
          r\in[d,2d].
\]
These cover the region since \(2(64/27)<6\). The **broad** grid
uses \(j=4,\ldots,11\) and omits a box only if
\((n/8)(2id)^2>2^{-16}\). The **fine** grid uses
\(j=12,\ldots,26\) with no omissions. There are 99 and 405 boxes.

The original jet cuts from the [axis proof](AXIS_ZERO_G.md#1-jet-cover)
apply with \(K<.000367\) and the lower bound on \(g+D\).
The broad grid also checks \(g<1/300\) with \(2^{-50}\) slack
and \(D<1/16\). At the physical positive jets use (2). For the fine
grid it suffices to use \(\Delta g\in[0,18]g,
\Delta D\in[-17,0]D\). For the broad grid the following refinement
of \(1\le\alpha\le35\) improves efficiency.

* With \(g_-,D_-\) clipped from below at zero, bound \(T\) below
  using \(2g_-(39/40)\) and \(D_+\) and above using \(2g_+\)
  and \(D_-\). Bound the denominator of \(\chi\) by
  \([3,3+1/39]\).
* Intersect \(0\le c\le1/4\) with the first logarithm in §2 divided
  by \(3V\). For the lower bound use \(P_-,g_+,D_+,\widehat g=1/40\)
  and \(t_-\) if \(t_->0\). For the upper bound use
  \(P_+,g_-,D_-,\widehat g=0\) and \(t_+\) when \(g_-+D_->0\)
  and \(t_+<1\). The actual logarithm is positive. A negative
  candidate lower bound can always be discarded.
* Bound \(\alpha\) below using the upper endpoint of \(\sigma\),
  and above using the lower endpoint when it exceeds \(1/2\).
  Empty intersections exclude the input. Only values of the
  variation are being enclosed.

An optional shear \(y=P-a(g-g_*)-b(r-r_*)\) uses the same
[containment test](NEGATIVE_JETS.md#3-direction-and-coordinate-change)
with velocities \((-P-a\Delta g-b\Delta r,\Delta g,\Delta r)\).
The enlarged first radius covers the sum of the unsheared radius
and the two absolute slope contributions. The code checks this by
interval arithmetic and checks every dyadic child displacement.
It may normalize by the first velocity if its upper endpoint is
below \(-2^{-10}\). This is a constant nonzero factor for each
variation along the flow. At the initial center the interval
calculation of \(r-27g/64\) supplies the rounding error, and the
two linear coefficients are \(-27/64,1\) in \(g,r\).

## 4. Regular evolution from the adjoint

Use the [adjoint axis series](AXIS_ADJOINT.md) for
\(b=G^2L\) at unit scale with \(N=28\) and cut \(x=7/32\).
Write \(C=\sqrt{Q/2}\), \(d/d\tau=C\,d/dx\),
\(a=(\log G)'\), \(p=(\log(G^3L))'\), where primes use \(\tau\).
Initialize the six physical variables
\[
 R=\frac{Q_x}{4C},\quad G,\quad a=\frac{CG_x}{G},\quad
 L=\frac b{G^2},\quad W=La+\frac{C b_x}{G^2},\quad N_0=La.
\]
Here \(W=Lp\) is the regularized volume velocity. It is distinct
from the axis quantity \(W_L\) used to label signs. The displayed
formula follows from \(G^3 L=Gb\) and avoids division by \(b\).
Thus the axis calculation remains regular when both small jets
are tiny. Only positive regular shots are asserted to exist.

The [six-variable physical equations](NEGATIVE_JETS.md#1-physical-variables-without-division-by-a-small-axis-jet)
transport the state and its variation. In particular
\(W'=RW-3aN_0\) and \(L'=W-3N_0\). The solver uses their original
degree-12 steps, exclusion conditions and [positive-end cones](MID_CONE.md).
It also excludes a violation of the
[scalar barrier](JET_SEPARATION.md#1-a-scalar-barrier-with-no-inverse-volume)
\(R+a/2>-\sqrt{G/2}\). At a terminal cone test the lower endpoint
of \(L\) is positive, so the solver recovers \(p=W/L\) and its
variation. The use of a common physical time starting at the
chosen axis cut changes only the flow component of the tangent.

All cuts and their squares and cubes are exact in binary64.
The [adjoint arithmetic](DOUBLE_WEDGE.md#1-the-range-from-one-to-two)
covers at most 29 pairs in each axis convolution and 32 terms in
each series sum. The degree-two input models have six error
columns. Signed paths have fewer than 256 roundings before the
\(2^{-44}\) allowance, and nonnegative tail paths have fewer than
4096 before \(2^{-38}\) widening. The
[physical arithmetic](NEGATIVE_JETS.md#5-arithmetic-and-replay)
and logarithm bounds are unchanged. Failure of an enclosure leads
to subdivision or failure of the tile. The two restart limits are
12,000 and 45,000, with a common subdivision depth limit of 55.

## 5. Verification and conclusion

The [driver](plus_flow.py) checks the parent source digests,
the rational bounds and the grid. The first command runs the
scalar exclusion. The second audits the [saved rows](plus_flow_tiles.txt).
The third recompiles both solvers and integrates one panel each.
The last two repeat all interval integrations of §3 and compare the rows.
Use Python 3 with assertions and Clang C++20 with the
[usual arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).

~~~sh
python3 -B plus_flow.py --scalar
python3 -B plus_flow.py --audit plus_flow_tiles.txt
python3 -B plus_flow.py --sample plus_flow_tiles.txt
python3 -B plus_flow.py --jobs 4 --record fresh_plus.txt
cmp fresh_plus.txt plus_flow_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Cone passes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Broad | 99 | 131,263 | 115,100 | 4,588,510 | 16,664 | 32,687 | 16,330 | 25 |
| Fine | 405 | 69,601 | 66,710 | 4,303,766 | 14,001 | 18,111 | 2,891 | 30 |

The rows give the status, the three arguments \(n,i,j\), then the
seven columns starting at nodes. Axis attempts include the initial
velocity checks, some of which can end in an input cut. The
8,892,276 trial steps include attempts that led to subdivision.
All panels passed. The final driver reproduced the pilot counts
on every panel. The scalar replay is separate.

Consequently no positive stationary shot remains. The
[properness argument](TUBE.md#6-from-the-derivative-to-connectivity)
makes the number of shots constant on the open positive half-line,
and it is one at large \(c\). This gives a single analytic graph
between the two ends. The derivative stays nonzero along the
whole graph, so the positive projected count vanishes. This
conclusion alone does not determine the negative graph or settle
connectivity at every finite order.
