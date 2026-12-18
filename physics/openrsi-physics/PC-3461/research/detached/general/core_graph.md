# A uniform band for possible slope contacts

Use the [contact problem](slope_contact.md) in the normalization
\(Q_x(0)=1\). The initial jets are \(g,P,D\), with
\[
 S=2(1-g)(P-g)-D,\qquad K=2gPD,\qquad X=\partial_P+2(1-g)\partial_D.
\]
We use the orientation of the late-cut residual \(\Phi\) in
[the half-line sign test](halfline_interval.md).

**Computer-assisted result.** Every regular stable half-line with
\(0<K<32/729\) and \(X\Phi\le0\) satisfies
\[
\begin{gathered}
 1/128<g<1/3,\qquad 1/16<P<3/4,\qquad 1/8<D<7/8,\\
 K>1/640,\qquad -15/16<S<1,\\
 g+D>15/64,\qquad P+D>29/64,\qquad
 g+P+D>183/256+2g^2/3.                                        \tag{1}
\end{gathered}
\]
In addition, \(g\le1/64\) forces \(P>3/16\).
There is also a piecewise quadratic bound (2). For each fixed \(g,S\),
**all possible nonpositive crossings lie in a slope interval of
length less than \(1/24\)**. Its location can be computed without
integrating an ODE. The argument gives no separation between nearby
roots inside it. Upward crossings need not lie in this interval.

The [signed count](slope_degree.md) is therefore the actual count over
all angular levels if \(g\le1/128\) or \(S\notin(-15/16,1)\).
For any \(g,S\), at most one solution has \(0<K\le1/640\).
Indeed \(XK=2g[D+2(1-g)P]>0\), so this is an initial interval of
allowed slopes. There is at most one crossing if every crossing is
strictly upward. Use the separate constant rule for \(S=0\).
The proof uses interval arithmetic outside Lean.

## 1. Locating the candidate set

Start with [the earlier positive domain](slope_contact.md#5-a-smaller-search-entirely-at-positive-angular-constant),
the [pressure cover](core_pressure.md) and the
[large-\(D\) cover](core_radial.md). These supply the upper bounds
on \(g,P,D,S\) and the lower bound on \(D\) in (1). For the computation
below even \(D<1\) suffices. All cuts are necessary conditions on a
hypothetical stable solution with nonpositive derivative.

Put \(q=1/32\), \(0\le i\le10,\ 0\le j\le11\), and
\[
 g_0=(i+1/2)q,\quad P_0=(2j+1)q,\quad
 x=g-g_0,\quad y=P-P_0,\quad |x|\le q/2,\quad |y|\le q.
\]
Take the coefficients \((a,b,c,h,k,l)\) from row \(12i+j\) of the
zero-indexed [table](core_graph.inc). In every tile containing a
candidate we have
\[
  |D-f_{ij}(g,P)|<q,\qquad f_{ij}=a+x(b+hx+ky)+y(c+ly).          \tag{2}
\]
The dyadic quadratics were chosen using exploratory shooting.
Their accuracy is irrelevant to the proof. We make no assumption
that the stable locus is a graph or that the samples see every component.

Use independent coordinates \(g,P,s\) with \(D=s+f_{ij}\).
Each tile passes the interval check \(-2<f_{ij}<4\). Thus \(-4<s<4\).
The **outer** calculation treats both closed intervals \([-4,-q]\)
and \([q,4]\) on every tile. Every leaf either rules out the candidate
or proves \(X\Phi>0\), giving (2). Now consider \([-q,q]\).

* **Pressure** uses all eleven \(i\) at \(j=0\), covering
  \(0\le P\le1/16\).
* **Warp** uses \(i=0,\ 0\le g\le1/128\), all \(j\) except 3 and 4.
  This leaves \(3/16\le P\le5/16\) on this warp slice.
* **Coarse and fine** cover that slice using §2. They check the
  entire needed \(D\) interval there.
* **Angular** uses \(i=0,\ 0\le g\le1/64\), \(j=1,2\).
  Together with the pressure check this covers \(P\le3/16\) for
  this larger range of \(g\).

In the outer, pressure, warp and angular calculations the axis series uses
\(Xg=0,\ XP=1,\ Xs=2(1-g)-c-kx-2ly\).
The [upper warp solver](interior_warp.md) constructs \(D\) in
the quadratic Taylor arithmetic before computing the germ. The
[driver](core_graph.py) retains the two angular enclosures, the
bound on \(g^2P\) by \(m\)-row, the running volume bound, conditioning
on the pressure and the orientation tests from that solver. It
intersects the physical \(D\) with \([0,1]\) and tests
\((6g-4)gP+P^2+2gD\ge0\), the earlier inequality multiplied by
\(g>0\). This avoids division by a box touching \(g=0\).

The axis truncation is 28 at \(x_{\rm cut}=1/2\), with
\(x_{\rm cut}=3/8\) when the lower bound on \(P\) exceeds \(7/16\).
The series tail test remains mandatory. The step selector uses the
\(1/4\) step up to state scale \(3/2\), with the same validated tail
test. When the unscaled radial velocity is strictly negative the
solver may also try the incoming test if \(\sqrt{3m-1}>.65\).
Then only the last incoming row can apply. It is valid on either
side of the turn by [the small-warp argument](interior_axis.md#2-positive-orientation-on-either-side-of-the-radial-turn).
The extra intersection of the varied radial difference used there
is optional and omitted here. The other three late tests still
require positive canonical radial velocity.

## 2. Small warp near the affine data

In the remaining pressure interval introduce the coordinates
\[
 s=g+P+D,\qquad g,\qquad H=P-g/2.
\]
They follow the first-order variation of the affine jet near \(g=0\).
Here \(1/512\le g\le1/128\), so the required \(H\) range is contained
in \([11/64,20/64]\) and \(0<s<3/2\).
The **coarse** calculation uses \(n/64\le H\le(n+1)/64\) for
\(11\le n\le19\) other than 15 and 16, and \(0\le g\le1/128\).
The **fine** calculation uses \(n/128\le H\le(n+1)/128\)
for \(30\le n\le33\), with \(g\) restricted to the required interval.
Both use the entire \(s\) range. The exact tangent for \(X/512\)
in these coordinates is \((3-2g,0,1)/512\).

Use [the axis solver](interior_axis.md) in its second chart with
\(P=H+g/2,\ D=s-3g/2-H\). We remove its ordering test \(P\le D\),
allow \(1/512\le D\le1\) and discard boxes missing
\(g\ge1/512,\ 3/16\le P\le3/8\). The upper pressure cut is
deliberately loose. Use the degree-28 axis test at \(1/2\) and
the same step selector as in §1. The cone with increasing \(K\)
uses \(XK/512\). Both implementations use the binary64 and compiler
assumptions of [the earlier cover](contact_interval.md#3-tests-and-arithmetic).
A failed enclosure leads to subdivision. A depth or work limit
without a proof fails the replay.

## 3. Exact consequences of the band

For each fixed \(g\), choose one row \(i\) whose closed warp interval
contains it. On pressure tile \(j\), put
\[
 T_j(P)=2(1-g)(P-g)-f_{ij}(g,P).
\]
Possible slopes satisfy \(|T_j(P)-S|<q\). Take the union of
these intervals on their respective tiles and then its interval
hull. The rational check bounds every \(T'_j\) from below by
\(\sigma_i>0\) using \(|x|\le q/2,\ |y|\le q\). Bound the total
downward jumps of \(T_j\) by \(J_i\). If the new quadratic at
\(y=-q\) minus the old one at \(y=q\) is \(d+ex+vx^2\), add
\(\max(0,d+|e|q/2+\max(v,0)q^2/4)\). The table satisfies
\[
                   2q+J_i<\sigma_i/24
\]
in every row. Thus between two admitted slopes the rise is at
least \(\sigma_i\Delta P-J_i\) and at most \(2q\), proving the
width claim even on tile boundaries.

The remaining bounds of (1) use rational subdivision. On a rectangle
\([g_-,g_+]\times[P_-,P_+]\) take the midpoint value \(z=f_{ij}\)
and radii \(r,t\). Bound \(D\) between \(d\) and \(2z-d\), with
\[
 d=z-q-|\partial_g f_{ij}|r-|\partial_P f_{ij}|t
       -|h|r^2-|k|rt-|l|t^2
\]
using midpoint derivatives. Discard rectangles with \(d\ge1\),
\(2g_-P_-d\ge32/729\) or \(g_-^2P_-\ge7/128\).
For the five lower bounds use endpoint arithmetic, in particular
\[
 S\ge2\min\{(1-g_-)(P_--g_+),(1-g_+)(P_--g_+)\}-(2z-d).
\]
For \(j\le2\) take \(g_-\ge1/64\) by the angular calculation.
This covers 6,680 rectangles including internal nodes. The check
uses exact rational coefficients throughout.

## Replay

From the problem directory, with Python, SymPy and C++20 Clang, run

~~~sh
python3 -B research/detached/general/core_graph.py --jobs 4
~~~

Use `--part` for a single group or `algebra`. The emitted C++ units
are hash-checked before compilation and readable via `--source`.
The counts include internal nodes. There are two outer roots per
tile and one root per tile in the other groups.

| Group | Tiles | Nodes | Positive leaves | Excluded leaves | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| outer | 132 | 1,300,720 | 2,257 | 648,235 | 29,313,632 | 27 |
| pressure | 11 | 1,229,449 | 173,915 | 440,815 | 61,308,795 | 24 |
| warp | 10 | 200,188 | 17,663 | 82,436 | 8,950,238 | 22 |
| angular | 2 | 177,668 | 18,477 | 70,358 | 8,444,166 | 23 |
| coarse | 7 | 335,347 | 39,135 | 128,542 | 12,690,587 | 29 |
| fine | 4 | 387,608 | 77,857 | 115,949 | 17,646,965 | 33 |
