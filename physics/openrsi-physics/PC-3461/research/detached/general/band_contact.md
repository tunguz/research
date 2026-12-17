# What a contact forces on the stable surface

Use the signed stable surface \(F=0\) and the shooting direction \(X\)
of the [contact problem](slope_contact.md). Measure the surface in
**Euclidean coordinates on initial data**
\[
     y=(2\log g,P,D),\qquad
     w=2(1-g),\qquad e(g)=\frac{(0,1,w)}{\sqrt{1+w^2}}.
\]
Here \(S=2(1-g)(P-g)-D,\ K=2gPD\), and \(X=(0,1,w)\) varies \(P\)
at fixed \(g,S\). The second fundamental form \(\mathrm{II}\) and
its covariant derivative below measure bending of the stable surface
in this particular coordinate system. They have no interpretation
as spacetime curvature.

**Computer-assisted necessary conditions.** If \(XF=0\) on the
surface, take the unit-speed surface geodesic starting in direction
\(-e(g)\). Write \(T\) for its velocity, \(n\) for the unit surface
normal, \(k=\mathrm{II}(T,T)=n\cdot T'\), and
\(k'=(\nabla_T\mathrm{II})(T,T)\). For every applicable row there
is a point along this geodesic satisfying the indicated conditions.
The points may differ between rows.

| At the initial point | Within length | At the indicated point |
|---|---:|---|
| \(XF=0\) | \(1/500\) | \(\lvert k\rvert>120\) |
| \(XF=X^2F=0\) | \(37/20000\) | \(\lvert k'\rvert>140000\) |
| \(XF=X^2F=0\) | \(77/40000\) | \(\lvert k\rvert>64\) and \(\lvert k'\rvert>64000\) together |

Each witness has \(\|T+e(g)\|<1/4\), hence \(|n\cdot e(g)|<1/4\).
It lies on the same signed sheet as the initial point and satisfies
\[
 31/1024\le g\le171/512,\quad 31/128\le P\le1/2,\quad
 1/8\le D\le1/2,\quad K<K_e,\quad g^2P<7/128.                  \tag{1}
\]
Here \(K_e\) is the [upper angular threshold](contact_upper.md).
We also impose
\[
    P-g>1/40,\qquad  -5/8192<D-f(g,P)<1/1024                     \tag{1a}
\]
on every tile containing the witness, with \(f\) as in §1.
In particular a uniform bound \(|\mathrm{II}(T,T)|\le120\) for
just these tangent directions over (1) and (1a) would rule out every
zero of \(XF\). The [compact contact argument](slope_contact.md)
then gives strict positivity. Section 4 explains how to test that
bound with first variations. This remains a conditional criterion. The proof below
establishes the necessity of substantial bending and an independent
exclusion of stable shots on one side of the band. It does not give
the required upper bound. See the [projected direction test](bend_normal.md)
for a stronger one-sided condition and the
[finite-cut estimates](slope_contact.md#8-a-signed-upper-bound-from-first-variations)
for methods of bounding the curvature integral.

## 1. A lower bound for stable shots regardless of orientation

Write \(f=f_{ij}\) for the [polynomial fit](core_graph.md#1-locating-the-candidate-set)
on a closed tile, with \(32g\in[i,i+1]\), \(16P\in[j,j+1]\).
At a hypothetical contact the
[lower](band_lower.md) and [upper](band_pressure.md) pressure bounds,
[small warp exclusion](band_axis.md), [second narrowing](band_width.md)
and [previous compact estimates](slope_contact.md#6-a-polynomial-band-in-the-interior)
give
\[
\begin{gathered}
 1/32<g_0<1/3,\quad1/4<P_0<1/2,\quad17/128<D_0<1/2,\quad
 P_0-g_0>1/32,\\
 K_0<K_e,\quad g_0^2P_0<7/128,\quad |D_0-f(g_0,P_0)|<1/2048.       \tag{2}
\end{gathered}
\]
The last bound holds on all tiles containing the point. Stable
shots nearby need not satisfy (2), since their slope derivative
could be positive.

For **every** stable shot satisfying (1) and \(P-g\ge1/40\),
in every tile with \(0\le i\le10,\ 3\le j\le7\) containing it,
\[
                 D-f(g,P)\notin[-1/32,-5/8192].                  \tag{3}
\]
At \(P=1/2\) take \(j=7\). The [replay](band_contact.py) uses two
closed strips in the independent variable \(s=D-f(g,P)\).
The outer strip is \([-1/32,-1/512]\) on \(2\le j\le7\). The inner
strip is \([-1/512,-1/2048]\) on \(3\le j\le7\), except on \((0,3)\)
where the upper endpoint is \(-5/8192\). All eleven warp rows are
covered. Both runs use the same regular axis series,
Taylor model and flow as the [polynomial band proof](core_graph.md).
Both the test on the row-dependent volume ratio and **every**
positive derivative exit have been removed. The outer computation allows
\(1/256\le g\le11/32,\ 23/128\le P\le1/2,\ 7/64\le D\le7/8\).
The inner one tightens the warp and pressure ranges to (1) and
uses \(P-g\ge1/40\). Its comparison discards a box only if the
binary64 upper bound is strictly less than the nearest binary64
number to \(1/40\), hence strictly less than \(1/40\).
Both use \(g^2P<7/128\), \(P+D\ge1/4\), \(K<0.04388929\), and
\((6g-4)gP+P^2+2gD\ge0\). The sum bound follows from (1) and
the last inequality is the initial volume derivative condition.
The solver intersects \(D\) with \([0,1]\) and uses the direct
and mean-value bounds for \(K\). It bounds \(m\) by the inherited
bisections and imposes the running volume bound \(G^3L\le2m^3(1-m)\)
using the upper enclosure of \(m\). The other
[necessary state tests](contact_interval.md#3-tests-and-arithmetic)
are unchanged. No success relies on positivity of a derivative.
These tests use the binary64, tail and splitting assumptions of
the cited solvers. A failed enclosure requires subdivision and
an unresolved tile fails the check.

## 2. A short geodesic starting at a contact

The stable set at (2) is an analytic regular surface, since \(S=0\)
already has strict orientation and \(dF\ne0\) by the
[signed graph](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign).
At \(XF=0\) the vector \(-e(g_0)\) is tangent. For
\(n=\nabla F/|\nabla F|\), differentiating \(F(y(t))=0\) twice at \(0\)
gives
\[
 k(0)=-\frac{X^2F}{(1+w^2)|\nabla F|}.
\]
Indeed the field \(X\) has constant coefficients along its own lines
in these coordinates. The geodesic satisfies \(T'=k n\).

Consider the three triples
\[
 (h,A,B)=(1/500,120,0),\quad(37/20000,0,140000),
                    \quad(77/40000,64,64000).
\]
Until the corresponding curvature threshold is exceeded, we have
\[
 |k(t)|\le A+Bt\qquad (0\le t\le h) .                          \tag{4}
\]
Initially restrict this argument to the geodesic's interval of
existence in the indicated open tangent cone and the interior of (1).
The first row gives (4) directly. The second uses \(k(0)=0\).
For the third, on each interval where \(|k|>64\) we have
\(|k'|\le64000\), and continuity gives \(|k|=64\) at its left
endpoint. This proves (4) in all cases.

Put \((0,a,b)=e(g_0)\). We have \(4/9\le a\le3/5,\ 4/5\le b\le1\).
Integrating (4) gives the following bounds throughout this interval.
\[
 \|T(t)+e(g_0)\|\le\delta=Ah+Bh^2/2\le.245,\quad
 \|y(t)-y(0)+t e(g_0)\|\le E=Ah^2/2+Bh^3/6\le.00024.
\]
Thus \(|g(t)-g_0|\le G_*=E/(6-3E)\), using \(e^{E/2}\le1/(1-E/2)\)
and \(g_0<1/3\). Since \(|e'(g)|\le2\),
\(\|T(t)+e(g(t))\|\le\delta+2G_*<1/4\).
Both \(P,D\) decrease, with total losses at most \(3h/5+E\) and
\(h+E\) respectively. These bounds stay strictly inside the jet
ranges (1). In particular \(g\) changes by less than \(1/20000\)
and \(P-g>1/32-3h/5-E-G_*>1/40\). In addition
\[
 (\log(g^2P))'\le\delta-2(4/9-\delta)<0,\qquad
                      (\log K)'<0
\]
by \(P<1/2,\ D'<0\) and \((\log g)'\le\delta/2\). This controls the remaining restrictions in
(1) without any assumption on the signs of nearby slope derivatives.

The geodesic continues up to \(h\) under (4). Indeed its position and
velocity have limits at any finite maximal time by (4). The angular
constants remain in a compact subinterval of \(0<K<32/729\).
By [stable compactness at varying levels](slope_double.md) the
only additional limit is the affine double end. At that end the
[limiting normal](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
is proportional to
\[
       -d\log(g^2P)+(1+\alpha)d\log K
       =(\alpha-1)d\log g+\alpha d\log P+(1+\alpha)d\log D,
       \qquad \alpha=(1-m)/(3m-1)>1 .
\]
This covector is strictly negative on the limiting velocity by
the bounds above, contradicting tangency. At a constant limit
the normal is proportional to
\((6m-2)d\log(g^2P)+dK/(gP^2)\), with the same contradiction.
These alternatives exhaust \(S=0\). A regular nonconstant limit
continues the geodesic by local existence and uniqueness. The strict
margins just proved prevent exit from the cone or (1).

## 3. Crossing the strip

The [coefficient check](band_contact.py) uses exact fractions.
Compare the initial and terminal values of \(f\) by first changing
\(g\) at fixed \(P_0\), then changing \(P\) at fixed \(g(h)\).
This comparison is between endpoint fits, independently of the
intermediate path of the geodesic. Each coordinate crosses at
most one tile boundary, since the changes are less than the
corresponding mesh widths.

For \(3\le j\le7\), \(|f_g|\le1.01\) and the absolute jump in
\(g\) is at most .00037. For \(2\le j\le7\),
\(-2.52\le f_P\le-.28\). When moving toward smaller \(P\) the loss
from a pressure jump is at most .00001, and its absolute size
at most .00154. For the jump bounds the program subtracts the
two quadratics on the common side and bounds the resulting quadratic
on the full side by its coefficients. No assumption of continuity
of the fit is needed.

Let \(L=(D_0-f(g_0,P_0))-(D(h)-f(g(h),P(h)))\).
The endpoint displacement bounds give
\[
\begin{aligned}
 L&\ge 4h/5-E+.28(4h/9-E)-1.01G_*-.00038>9/8192,\\
 L&\le h+E+2.52(3h/5+E)+1.01G_*+.00191<1/32-1/2048 .
\end{aligned}
\]
The last inequalities are checked rationally in all three rows.
Hence (2) places the endpoint strictly inside the excluded strip (3).
This contradiction proves the three necessary conditions over (1)
before imposing the strip in (1a).

**Localization of the witnesses.** In each row let \(t_*\) be the
infimum of the times when that row's strict curvature inequalities
hold inside the tangent cone and (1). For the third row we require
both inequalities together. Before \(t_*\) the bounds of §2 apply
and extend by continuity through \(t_*\). In particular the stricter
initial pressure and \(D\) bounds after (2) give
\[
 P(t_*)\ge P_0-3h/5-E>31/128,\quad
 P(t_*)-g(t_*)>1/32-3h/5-E-G_*>1/40,
\]
\[
       1/2>D(t_*)>17/128-h-E>1/8 .
\]
For any tile containing this point, compare its fit with an initial
one as above. If \(t_*>0\), the upper bound on \(L\) still holds
using \(t_*\le h\), and monotone decrease of \(P,D\) gives
\(L\ge-1.01G_*-.00038\). Thus
\[
 -1/32<D(t_*)-f(g(t_*),P(t_*))<1/2048+1.01G_*+.00038<1/1024.
\]
Apply (3) to improve the lower endpoint to \(-5/8192\).
If \(t_*=0\), (2) already gives these bounds. Since all the
inequalities in (1a) are strict on every closed tile through the
point and there are only finitely many tiles, they persist nearby.
This proves (1a) for a witness in the indicated row even if the
strict curvature inequalities hold only at times approaching \(t_*\).

## 4. A test with only first variations

The first row can be used without numerically differentiating the
stable surface. In the [first-variation formula](contact_integral.md#5-a-common-integral-formula-for-the-curvature-tests)
use the axis functions \(\pi,U_i,E_i,K\) as functions of \(y\)
and take all straight-line derivatives in \(y\). This gives
\(\mathfrak n=\nu\,dF\) and
\(\mathfrak b(T,T)=\nu\,d^2F(T,T)\) for
\(\mathfrak n(T)=0\) and the same \(\nu>0\). The change of variables
is valid by the chain rule. The second derivatives of the coordinate
map contribute precisely \(\mathfrak n\) applied to the coordinate
acceleration in the old variables. The integral term uses only the
first derivative of the input line. Therefore
\[
                 |k|=\frac{|\mathfrak b(T,T)|}{|\mathfrak n|}.
\]
To rule out every contact it would suffice to bound this ratio by
120 at stable shots satisfying (1) and (1a) with unit tangent
\(\|T+e(g)\|<1/4\). An independent obstruction would be to bound
the third-order row in the same cone. The present calculation does
not establish either bound.

## Replay

From the problem directory, run

~~~sh
python3 -B research/detached/general/band_contact.py --jobs 4
~~~

This requires Python 3.9+ with SymPy and Clang C++20 with assertions.
Use `--part algebra` for the exact coefficient and displacement checks,
`--part sample` to include six interval tiles, or `--source` to inspect
the hash-checked translation unit.

All 66 outer tiles passed with zero derivative exits. The counts below include
internal nodes. Every tree has one more leaf than internal nodes.

| \(j\) | Tiles | Nodes | Excluded leaves | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|
| 2 | 11 | 39,405 | 19,708 | 1,520,372 | 17 |
| 3 | 11 | 244,915 | 122,463 | 10,131,656 | 23 |
| 4 | 11 | 187,529 | 93,770 | 8,743,494 | 22 |
| 5 | 11 | 214,563 | 107,287 | 10,065,017 | 22 |
| 6 | 11 | 178,013 | 89,012 | 7,791,891 | 22 |
| 7 | 11 | 185,439 | 92,725 | 8,758,978 | 22 |
| All | 66 | 1,049,864 | 524,965 | 47,011,408 | 23 |

The second calculation gave the following complete trees, again
with zero derivative exits. The row for \(j=3\) includes the
separately compiled corner \((0,3)\), with 1,053 nodes, 527 leaves
and 28,551 trial steps. An attempt on this corner with the smaller
width \(1/2048\) reached the depth limit. The replay starts over on
the entire required strip with the wider allowance there.

| \(j\) | Tiles | Nodes | Excluded leaves | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|
| 3 | 11 | 59,607 | 29,809 | 2,688,237 | 19 |
| 4 | 11 | 271,133 | 135,572 | 13,535,278 | 22 |
| 5 | 11 | 309,827 | 154,919 | 15,579,518 | 18 |
| 6 | 11 | 261,041 | 130,526 | 13,613,280 | 19 |
| 7 | 11 | 229,549 | 114,780 | 13,074,637 | 18 |
| All | 55 | 1,131,157 | 565,606 | 58,490,950 | 22 |

Use `--part` or `--source` with `outer`, `inner` or `corner`
for one group.
