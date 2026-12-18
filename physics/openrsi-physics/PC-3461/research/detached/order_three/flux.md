# An earlier exclusion from a downward crossing

Use the [central-flux choice](reversal.md#flux-selected-axis). This
criterion works with either sign and at every order. The independent
choice by the middle zero is **not** used. Write
\[
 H=GP,\quad h=\sqrt{K/2},\quad T=\log(GH),\quad
 R=Q_x-Q(\log H)_x,\quad dx/ds=\sqrt Q,\quad r=Q_x/\sqrt Q.
\]
At a maximum \(x_*\) of \(T\), take the inward direction for which
\(R(x_*)\le0\). Use \(J=KG/H^2,\ L=H/G^2,\ a=(\log G)_s,\ z=(\log H)_s\).
The [energy and flux equations](reversal.md#flux-selected-axis) give
\[
 R_x=2G-J,\qquad r_s=6G-2-r^2/2,\qquad
 6G-4+L+J=r(a+z)-a^2+az-z^2 .                         \tag{1}
\]

## First crossing bound

At any interior point \(y\) with \(T_s(y)>0,\ R(y)>0\) put
\[
 D=\frac{16+\max(0,r(y))^2}{32},\quad
 B=\min(1,\max(3/5,D)),\quad \ell=h/B^2 .
\]
Then
\[
 \boxed{\quad (GH)(y)\le h\max\{G(y),3/5-\ell/5,D-\ell/8\}.\quad}    \tag{2}
\]
Use the smaller of this bound and the earlier [inequality (3)](reversal.md#a-restriction-at-every-interior-sample).

**Proof.** If \(H(y)\le h\) the first term suffices. Otherwise the
concavity of \(T\) places \(y\) strictly before \(x_*\) with \(T\)
strictly increasing between them. Analyticity rules out any flat
interval of maxima since the derivative is positive at the sample. On some subinterval \(R_x<0\),
so \(H<h\) by (1). At the first crossing \(c>y\) of \(H=h\) we
have \(c<x_*,\ z(c)\le0\), and \(J(c)=2G(c)\). Write \(m=G(c)\).
On \([y,c)\) the strict increase of \(GH\) and \(H>h\) give
\(G<m\). In particular \((GH)(y)<mh\).

If \(8m-4+L(c)\le0\), then \(m\le1/2-L(c)/8\). Otherwise the last
equation in (1) forces \(r(c)>0\) since \(a+z=T_s>0\). Completing
the square in \(a\) gives, at \(c\),
\[
 8m-4+L(c)\le r^2/4+3rz/2-3z^2/4\le r^2/4 .
\]
The scalar comparison for \(r_s\) on \([y,c]\) gives
\(r(c)^2\le\max\{12m-4,\max(0,r(y))^2\}\). Indeed the square
root of this maximum is a nonnegative constant supersolution.
We square its bound only in this case with \(r(c)>0\).
The two alternatives give
\[
 m\le\max\{3/5-L(c)/5,D-L(c)/8\}.
\]
This also includes the earlier nonpositive case. Since \(L(c)>0\)
and \(m<1\), we have \(m\le B\). Now \(L(c)=h/m^2\ge\ell\), proving
(2).

## Interval implementation

The [solver](middle.cpp) in flux mode checks the axis inequality
\(q>(1-q)g^3\) and the [interior bounds](flux.hpp) with
\(H=G(2G(1-G)+rA+U)-A^2\) and
\(H_s=2G(A+rU)+G^2V-AU\). The strict tests
\(rH-H_s>0,\ GH_s+AH>0\) imply \(R>0,\ T_s>0\).
The additional crossing mode uses (2) on \(0<K\le1/128\), with
the lower estimate \(h\ge8K\), and intersects the enclosure of
\(K\) with the requested band. All rejections require strict
separation. In either mode the selected initial warp satisfies
\(g<3/4\) by [the axis bound](reversal.md#proof-of-the-axis-bound).
Thus 96 by 128 starting squares suffice.

Both flux modes keep the [quadrant and Sturm tests](middle.md#counting-the-zeros)
and [fixed-angular direction](middle.md#fixed-angular-variations).
They omit every orientation test at the middle zero. At \(b\ge4\)
the [unrestricted return estimate](../positive_orders/next_cap.md)
applies when the initial curvature is strictly negative since the
inward signs agree. Otherwise the original size guards and variation
weights apply. The default step numerator is .37 and the third splitting
weight is 12. The cover uses the same 56 starting intervals per
square, closed bisection and depth limit as in [the middle
calculation](middle.md#interval-cover).

### Additional tests

In the two \(\mathrm{rise}\) squares let
\[
 M=\min(1,\max(2/3,D)),\quad C=6G-4,\quad
 E=r^2/4+3ra/2-3a^2/4-C.
\]
Here \(D\) is the sample bound in (2). At any match \(J<E\) by
completing the square in \(z\) in (1) and using \(L>0\). Suppose
\(r>0,\ G>1/2\) and either \(G\ge2/3\) or
\[
                   0<a<r,\qquad 2ra-a^2<C .
\]
In the latter case the quadratic \(r(a+z)-a^2+az-z^2-C\)
is positive at the actual \(z\), negative at both 0 and \(r\),
and its vertex \((r+a)/2\) lies between them. Hence \(0<z<r\),
so \(R,T_s>0\). In either case the proof of [the earlier
inequality (3)](reversal.md#a-restriction-at-every-interior-sample)
gives \(J>2G^3/M^2\). The truncation at one is valid because
the actual maximum of \(G\) on the comparison interval is less
than one. Thus \(EM^2<2G^3\) rejects the match.

For the shorter steps below, let \(b=-r,\ U=\lambda u,\ V=-\lambda v\)
as in the [divided shot](middle.md). We use the [early cap
tests (2a)](../order_two/neg_low_phase.md#earlier-entry-into-the-terminal-cap)
and [energy test (1)](orient_energy.md). They give \(2<bV/U<6\)
up to the right axis. The proofs of persistence and the ratio
bounds are independent of the signs of \(U,V\). At order three
the terminal signs in divided coordinates are \(u>0,\ v<0\)
for either initial sign. Therefore a successful cap test permits
advancing directly to quadrant seven, indexed from zero.

There is also a late exclusion in that quadrant for \(\lambda<0\).
Then \(U<0\) throughout the remaining segment. At a sample with
\(b\ge b_0\ge1\), write
\[
 G_m=G_{\rm sample}+2\max(0,A_{\rm sample})/b_0 .
\]
If \(b_0^2/2+2-6G_m>0\), then \(b\ge b_0,\ G\le G_m\) persist.
Indeed while \(b\ge b_0\), the positive part of \(A\) decays at
least exponentially at rate \(b_0/2\) by \(A_s=U-bA/2\). Its
integral gives the bound for \(G\), keeping \(b_s>0\).
Put \(\eta=-bv/u\). If at the sample for some \(d\ge4\)
\[
       bv+du<0,\qquad (3d-10)b_0^2+d(2-(6+d)G_m)>0 ,
\]
then \(\eta>d\). The [ratio equation](orient_energy.md#proof)
gives \(b\eta_s>0\) at every subsequent contact with \(d\).
This contradicts \(\eta\to10/3\). The solver tests finitely many
values of \(d\) between 4 and 12.

The modes called short, scaled, section and edge all add these
cap and late exclusions to the crossing test and use numerator
.31. Short uses splitting weight 108. Scaled adds the [order-two
change of basis](../order_two/pos_flux.md) with exact powers of two.
Section uses that same basis, weight 24 and the [six additional
variation tests](orient_return.md) for \(\lambda<0\). Edge adds
the input bounds (3) below to section. The full proofs of (3) use
none of these four modes.

## Order-three bounds for the entire lower band

Take a non-affine match at order three with \(0<K\le 1/128\),
both inward signs allowed. Use the flux-selected end, with
\(Q_x(0)=1,\ g=G(0),\ p=P(0)\). Write \(D_0=K/(2gp)\),
\(w=p+D_0,\ q=D_0/w\). Then
\[
 \boxed{0<128g<9,\quad 26<128q<124,\quad
        11/16<w<15/16,\quad 3/32<K/g<3/8.}                \tag{3}
\]
In particular
\[
   8K/3<g<32K/3,\qquad p>11/512,\qquad D_0>143/1024.
\]
If \(K\le 3/4096\), then \(128g<1\). If \(K\ge 1/256\),
then \(128g>4/3\). At every match in (3) with **\(128g\ge5\)**,
the [one-end criterion](../README.md#only-one-end-needs-to-pass-the-test)
holds. Thus any possible failure is confined to \(128g<5\).

### Proof by interval subdivision

The initial domain in \(128g,128q\) is covered by the closed unit
squares in \([0,96]\times[0,128]\). This uses the [flux selection
inequality](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
and the axis bound above. Zero is included as a box boundary.
The argument only invokes necessary conditions for \(K>0\).
Every panel covers all 56 initial intervals of the tilted coordinate.

| Calculation | Starting squares | Terminal boxes | Strict derivative tests | Maximum depth |
|---|---:|---:|---:|---:|
| [Outer](outer.txt) | 11,136 | 7,371,470 | 0 | 17 |
| [Sides](sides.txt) | 270 | 6,596,654 | 0 | 19 |
| [Strip](strip.txt) | 882 | 4,094,364 | 0 | 17 |
| [Regular](regular.txt) | 392 | 7,423,369 | 321,064 | 31 |

* Outer excludes every square with \(128g\ge9\). Sides excludes
  \(128q\le26\) or \(128q\ge124\) for \(128g\le9\). Both use
  ordinary flux mode except for the two rise panels adjacent to
  \(q=1,\ 0\le128g\le2\). Every terminal box excludes a match.
* Strip covers the remaining rectangle \([0,9]\times[26,124]\).
  It may also terminate if its input intervals establish the two
  strict bounds on \(w\) and \(2q(1-q)w^2=K/g\) in (3). In this
  mode a successful derivative test forces subdivision. The
  derivative tests play no role in confining the parameters.
  Shared faces with excluded panels are excluded, giving the
  strict inequalities in (3).
* Regular covers \([5,9]\times[26,124]\) by flux and section modes.
  Here every terminal box either excludes a match or gives a strict
  fixed-\(K\) derivative test. No regularity conclusion uses the
  strip acceptance rule. A single match can lie in several boxes.

The [travel-time refinement](crossing.md) and the [independent
exclusion near \(G=1\)](tail_pinch.md) give additional necessary
conditions. Neither is needed for these counts. The two choices
of end in the [main proof](README.md) and this lower-band proof
are independent. All these results are outside Lean.

## The remaining derivative problem

Write \(S_{ij}=[i,i+1]\times[j,j+1]\) in the coordinates
\((128g,128q)\). After the regular cover, only \(i=0,\ldots,4\)
and \(j=26,\ldots,123\) can be needed. The [extra cover](extra.txt)
tests 88 further squares of row \(i=4\) on the entire lower band.
All its tests use section mode. It leaves just \(78\le j<88\) in
that row. We divide the calculation at \(K=1/256\).

**At or below \(1/256\).** By concavity of \(q(1-q)\), (3) rules
out \(S_{ij}\) if
\[
  \frac{2i}{128}\left(\frac{11}{16}\right)^2
  \min_{y\in\{j,j+1\}}\frac{y(128-y)}{128^2}\ \ge\ \frac1{256}.
\]
This excludes all ten remaining squares of row four and the
68 squares \(30\le j<98\) of row three. The [bottom cover](bottom.txt)
uses edge mode and covers **all 30 other squares in row three**.
The lower endpoint zero is only a box boundary. Consequently
\[
  0<K\le1/256,\quad \text{failure of the one-end criterion}
          \quad\Longrightarrow\quad 128g<3 .
\]
The three remaining rows contain 294 squares before separating the
signs.

**At or above \(1/256\) up to \(1/128\).** The consequence of
(3) that \(g>8K/3\) excludes row zero. We apply the [narrow cover](narrow.txt)
to additional squares of rows one through three. Each panel is a
full angular derivative test on \(1/256\le K\le1/128\). Both halves
include the shared level, where either proof may be used. The upper
half leaves \(4\cdot98-88-150=154\) squares.

| Additional calculation | Starting squares | Terminal boxes | Strict tests | Maximum depth |
|---|---:|---:|---:|---:|
| Extra | 88 | 5,272,406 | 1,365,668 | 41 |
| Bottom | 30 | 2,077,885 | 473,065 | 26 |
| Narrow | 150 | 10,619,263 | 976,393 | 42 |

The [coarse list](coarse.txt) records the exact complements of these
calculations. A line with entries \(m,i,a,b\) means \(a\le j<b\)
in row \(i\). Here \(m=0\) is the lower half and \(m=1\) the upper.
These are enclosures of the remaining problem. They include squares
that were never tested as well as inconclusive ones. Shared faces
of a covered square already pass. We have not subtracted the
[four smaller pilot panels](orient_energy.md#local-tilt-pilot-at-four-difficult-returns)
from this list. The [fine calculation](band.md) checks all 154
upper squares and reduces the lower list to [prelow.txt](prelow.txt).

### Distinguishing the signs

The [axis equations](../../../MATCHING.md#2-initial-data-without-a-coordinate-scale)
give
\[
  \lambda=G_{xx}(0)=(3-2g)w(q-q_0),\qquad
  q_0=\frac{2(1-g)}{3-2g}\left(1-\frac{g}{w}\right),
  \qquad W(0)=-10\lambda/3 .
\]
Both factors of \(q_0\) are positive and decrease with \(g\), and the
second increases with \(w\). Thus the lower and upper bounds of
\(128q_0\) in row \(i\) are obtained from (3) at
\(((i+1)/128,11/16)\) and \((i/128,15/16)\) in \(g,w\).
Rounding both down gives the following necessary restrictions.

| \(i\) | Positive inward \(W\) | Negative inward \(W\) |
|---|---|---|
| 0 | \(j\le85\) | \(j\ge84\) |
| 1 | \(j\le84\) | \(j\ge82\) |
| 2 | \(j\le83\) | \(j\ge81\) |
| 3 | \(j\le82\) | \(j\ge80\) |
| 4 | \(j\le81\) | \(j\ge79\) |

Intersecting with the coarse list gives the following upper bounds
on the numbers of starting squares to check. Some admit both signs.

| Before fine subdivision | Either sign | Positive inward \(W\) | Negative inward \(W\) |
|---|---:|---:|---:|
| \(0<K<1/256\) | 294 | 177 | 125 |
| \(1/256\le K<1/128\) | 154 | 106 | 57 |

On the upper half every remaining row-one square has
\(j<81\), so any failure for negative inward \(W\) has \(128g>2\).
Indeed the face \(128g=2\) was included in the row-one tests.
For \(K\le3/4096\) only row zero is needed for either sign. In that
range (3) also gives \(G_x(0)=p-2g(1-g)>3/512\).

## Reproduction

From PC-3461 run the [checker](flux.py) with Python assertions enabled
and the [arithmetic assumptions](../positive_orders/README.md#3-interval-cover-and-arithmetic)
of the main proof.

~~~sh
python3 -B research/detached/order_three/flux.py --records-only
python3 -B research/detached/order_three/flux.py --jobs 8
~~~

The first command checks the algebra, panel coordinates, counters,
partitions and remaining ranges. The second also recompiles the
[solver](middle.cpp) and recomputes every interval panel. The
[record format](middle.md#positive-sign-on-the-adjoining-band) is
the same as for the upper covers. The headers and compiler flags
are selected by the first field. The cover file determines the
angular interval. All saved panels were generated by integration.
Only representative panels received a second integration in this run.
