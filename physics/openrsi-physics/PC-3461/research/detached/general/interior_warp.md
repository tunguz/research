# Positive slope derivative throughout the next warp strip

Use the regular stable half-lines and notation of
[the compact search problem](slope_contact.md#4-a-closed-search-region-with-explicit-bounds).
Write \(g=G(0)\), \(P=G_x(0)+2g(1-g)\), \(D=K/(2gP)\) and
\(S=2(1-g)(P-g)-D\) in the unit inward normalization.
Let \(X=\partial_P+2(1-g)\partial_D\) at fixed \(g\),
and let \(\Phi\) be the actual minus stable log-volume velocity on a late cut.

**Computer-assisted theorem.** For both signs of \(S\), on the full
angular range \(0<K<32/729\),
\[
                 g\ge11/32\quad\Longrightarrow\quad X\Phi>0 .
\]
This excludes simultaneous first- and second-derivative zeros there
by excluding a first-derivative zero alone. For every such \(g\) the
[signed count](slope_degree.md) therefore gives the actual number of
solutions at prescribed \((g,S)\), at most one. For \(S=0\) use the
separate constant solution rule and
[its derivative](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).
The new range concerns negative \(S\), since the
[positive sign theorem](slope_upper.md) already reaches \(g=1/3\).
In addition, when \(1/3\le g\le 11/32\), the same derivative sign
holds for \(P\le3/8\) and for \(P\ge7/16\). Each of those slope
intervals can therefore contain at most one solution for a prescribed
pair. This restriction alone gives no count over the whole slope line.
The proof uses interval arithmetic outside Lean.

The [complementary angular proof](interior_corner.md#joining-the-covers)
now covers the omitted parts and gives the result for every \(g\ge1/3\).

## Cover in the initial jets

The [previous bound](contact_interval.md#5-extension-to-the-middle-of-the-warp-range)
covers \(g\ge1/2\) and \(P+D\le1/4\). It suffices to consider
\[
 1/3\le g\le1/2,\quad 0<P<1/2,\quad 0<D<4,\quad P+D\ge1/4 .
\]
Indeed an outstanding case has \(g^2P<7/128\) and \(D<4\) by the
[raw bounds](slope_contact.md#4-a-closed-search-region-with-explicit-bounds),
so even \(g\ge1/3\) gives \(P<63/128\).

Use \(0\le i<11,\ 0\le j<16\), omitting \((10,12),(10,13)\), and
\[
 g_0=1/2-(2i+1)/128,\quad P_0=(2j+1)/64,\quad
 x=g-g_0,\quad y=P-P_0,\quad |x|\le1/128,\quad |y|\le1/64 .
\]
The last row reaches \(21/64<1/3\). Its omitted tiles span
\(3/8\le P\le7/16\), with both endpoints covered by the adjacent
closed tiles. The verifier may discard boxes whose upper bound on
\(g\) falls below \(0.333333333333333<1/3\).
For each tile take row \(16i+j\) of the zero-indexed
[coefficient table](interior_warp.inc) and use independent variables
\((g,P,s)\) with
\[
 D=s+f(g,P),\qquad
 f=C_0+x(C_1+C_3x+C_4y)+y(C_2+C_5y),\qquad -1\le s\le4 .
\]
The verifier checks \(0<f<1\) over the whole tile, giving full
coverage of \(0\le D\le4\). The shear follows the shape of the
stable set to reduce interval growth. The dyadic coefficients
were chosen using local polynomial fits to approximate shooting data.
Their accuracy plays no role in the proof. There is no assumption that
the solution set is a graph, or that any component meets the samples.

Construct \(D\) inside the degree-two Taylor model before the regular
axis recurrence. The exact tangent weights become
\[
     Xg=0,\qquad XP=1,\qquad Xs=2(1-g)-C_2-C_4x-2C_5y .
\]
Use their interval enclosures in the initial series, derivative bounds
and propagated variation. The weights for the six quadratic monomials
follow by the product rule. The angular variation is still
\(XK=2g(D+2(1-g)P)>0\).

## Tests on each box

The [driver](interior_warp.py) constructs the translation unit from
[the previous solver](contact_middle.py) and
[the incoming cone rows](halfline_interval.cpp). In addition to the
raw bounds above, require
\[
 6gP-4P+P^2/g+2D\ge0,\qquad K=2gPD\le K_e<0.04388929 .
\]
The first is the [axis log-volume derivative](slope_upper.md#1-the-algebraic-exclusions)
multiplied by \(P>0\). The second uses
[the upper angular theorem](contact_upper.md).

For a box with upper bound on \(K\) below \(0.04388932\), enclose
\(m\) by two independent 18-step bisections on \([343/1024,1/2]\).
As in [the previous bisection](contact_interval.md#3-tests-and-arithmetic),
update a lower bound only if its trial angular constant is strictly
above the input interval and an upper bound only in the opposite case.
The angular constant decreases with \(m\) and its value at \(343/1024\)
exceeds \(0.04388932\). The bisection endpoints are exact dyadics
with denominator dividing \(2^{28}\).
Let \(m_-,m_+\) be the resulting bounds and \(a=\lfloor256m_-\rfloor\).
Take \(n\) from the following table.

| \(a\) | below 88 | 88 | 89 | 90 | 91 | 92–93 | 94–95 | at least 96 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(n\) | 32 | 26 | 24 | 22 | 20 | 18 | 16 | 14 |

A box satisfying \(g^2P>2m_+^3(1-m_+)n/32\) is finished. Indeed
\(2m^3(1-m)\) increases on the interval. For \(a<88\) this is
the volume bound. Otherwise \(n\) majorizes all later thresholds in
[the earlier regular-axis table](halfline_interval.md#3-regular-axis-interval-coverage).
When the angular enclosure is unavailable, use only raw tests, flow
exclusions and subdivision.

Apply the [physical polynomial flow](slope_faces.md#the-polynomial-flow-and-the-velocity-constraint)
from the degree-24 axis series at inward coordinate \(3/8\), keeping
the same tail estimates, state exclusions, binary64 assumptions,
and [conditioning on volume velocity](../../../VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut).
The log-volume displacement \(u=3\log(G/m)+\log(L/L_0)\), called
`U` in the code, must be nonpositive, and \(M=-u/(3m-1)>0\)
at finite cuts of nonconstant stable shots. Intersect **values** only.
Use the unchanged physical variation with the reference \(m\) frozen.
In particular \(\delta u=3\delta G/G+\delta L/L\).

Try all eleven [incoming rows](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant)
with the same necessary barriers and strict tangent tests. The
canonical radial lower bound on stable trajectories holds by
[the radial theorem](../../../MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates).
Using the larger propagated radial interval in the tests is safe.
If inconclusive, also try the three [late positive cones](contact_interval.md#3-tests-and-arithmetic)
from the previous verifier. Failure of all tests leads to further
integration or exact dyadic subdivision. Each split checks the
center displacements. A computational budget failure invalidates
the tile.

## Sharper volume test for the lower tiles

For \(i>7\) or \(i=7,\ j\ge8\), use three additional bounds.
The algorithm otherwise agrees with the one above.

1. Intersect the direct enclosure of \(K\) with \([0,0.04388930]\)
   and the mean value enclosure about the center of the current
   box, using
   \[
     \nabla_{g,P,s} K =
      (2P(D+g f_g),\ 2g(D+P f_P),\ 2gP).
   \]
   The gradient here uses \(D=s+f\) throughout the full box, before
   any restriction to \([0,4]\).
2. At **every** integration cut impose \(G^3L\le 2m_+^3(1-m_+)\),
   even when the state is far from the limiting equilibrium.
   This follows by volume monotonicity. Taking \(m_+=1/2\) if the
   angular enclosure is unavailable recovers the old \(1/8\).
3. Strengthen the value restriction on \(u\). Use the
   [physical velocity variables](../../../VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut)
   \(p=(\log(G^3L))'\), \(H=(\log L)'\),
   \(J=K/(G^3 L^2)\), \(\Delta=4R-2(p+H)/3\).
   Suppose \(\Delta>0,\ L>3/4\) and \(2G-J>0\).
   At fixed \(L\), \(T=6G+L+J-4\) has increasing derivative
   \(T'(u)=2G-J\), so
   \[
       (-u)(2G-J)\le T(0)-T(u)
       =T(0)-p\Delta+2H^2/3\le T(0)+2H^2/3 .
   \]
   By the same second derivative estimate as in the velocity bound,
   \[
    0\le -u\le\frac{(4m/3+J_0)L_0(L-L_0)^2/\min(L,L_0)^3+
                                 2H^2/3}{2G-J}.
   \]
   Here \(L_0=2-2m\) and \(J_0=2-4m\). No derivative of this bound
   enters the variational tests.

## Replay

From the problem root with Python 3.9+ and Clang C++20 run

~~~sh
python3 -B research/detached/general/interior_warp.py --jobs 2
~~~

Use `--source basic` or `--source improved` to inspect the generated C++ or `--tile 3 5` to replay
one tile. The complete cover gave the following counts.

| \(i\) | Nodes | Positive cones | Exclusions | Attempted steps | Max depth |
|---|---:|---:|---:|---:|---:|
| 0 | 26,686 | 3,377 | 9,974 | 1,383,876 | 23 |
| 1 | 30,876 | 3,896 | 11,550 | 1,618,626 | 24 |
| 2 | 39,856 | 5,398 | 14,538 | 2,152,232 | 24 |
| 3 | 50,038 | 7,028 | 17,999 | 2,768,526 | 24 |
| 4 | 59,714 | 8,056 | 21,809 | 3,409,512 | 24 |
| 5 | 75,046 | 9,512 | 28,019 | 4,406,838 | 26 |
| 6 | 102,496 | 11,105 | 40,151 | 6,444,580 | 26 |
| 7 | 106,388 | 14,301 | 38,901 | 7,067,123 | 26 |
| 8 | 102,938 | 12,566 | 38,911 | 6,688,846 | 26 |
| 9 | 173,548 | 22,249 | 64,533 | 15,797,975 | 34 |
| 10, partial | 158,780 | 18,995 | 60,402 | 13,934,326 | 38 |
| All 174 tiles | 926,366 | 116,483 | 346,787 | 65,672,460 | 38 |

## The two omitted tiles near the upper angular endpoint

**Additional computer-assisted theorem.** On
\[
 1/3\le g\le11/32,\qquad 3/8\le P\le7/16,\qquad
 0.043889301-2^{-14}\le K<32/729 ,
\]
we have \(X\Phi>0\) **outside the following subrectangle**, using the binary64 literal \(c=0.0438893\)
\[
   1/3\le g\le43/128,\quad 27/64\le P\le7/16,\quad 0\le c-K\le2^{-16} .
\]
The main angular interval includes \(m\le348/1024\),
by direct substitution in \(K(m)=8m^3(1-m)^2(1-2m)\).
As above, the upper angular theorem already covers \(K\ge K_e\).

### Direct angular chart

Let \(c\) be the binary64 literal \(0.0438893\), so
\(0.04388929<c<0.043889301\). Change the third independent variable to
\[
    s=c-K,\qquad D=(c-s)/(2gP),\qquad
    Xs=-((c-s)/P+4gP(1-g)).
\]
After the upper angular exclusion the required range lies inside \(0\le s\le 2^{-14}\).
The only required exception in these coordinates has
\(g\le43/128,\ P\ge27/64,\ s\le2^{-16}\). In fact,
\(0.04388929-2^{-16}>K(1381/4096)\), so this exception requires only \(m<1381/4096\).
The [complementary calculation](interior_corner.md) is independent
of the angular chart.
Use the inverse Taylor model of the regular jet solver to construct
\(D\) with its derivative. The shear table does not enter the resulting
jet or its derivative. It is sufficient to test \(S<0\), by the
[positive sign theorem](slope_upper.md) and the separate constant
case. At the axis, \(6gP-4P+P^2/g+2D\ge0\) implies the useful bound
\[
 K\ge (4g-6g^2)P^2-P^3
   =32/729-(P-4/9)^2(P+2/9)-6(g-1/3)^2P^2 .
\]
Apply the same improved velocity and volume tests, using the
angular interval directly. The ordinary step can be doubled
from \(1/8\) to \(1/4\) in the second tile when the velocity
scale is at most \(3/2\), with all tail and error tests unchanged.

### Verification of the angular interval

On tile \((10,12)\) take \(s\in[0,1/16]\) and certify the prefix
\([0,2^{-14}]\). Subdivision visits the lower child first and
returns immediately on any failure. On every ancestor containing
\(2^{-14}\) in its interior the split, if needed, is in \(s\).
Indeed all such ancestors have \(s\in[0,2^{-a}]\),
\(4\le a\le13\), with center \(x\) equal to radius \(r\).
The original two other radii give
\(h=\max(1/128,0.72/64)=0.01125\). Hence
\[
    r>\min(0.06h,\max(0.001h,0.045x)).
\]
The margins exceed rounding errors by orders of magnitude.
By induction no split of \(g,P\) occurs on these ancestors.
A visit to a node wholly above the prefix therefore certifies
the entire closed prefix. A failure before that visit aborts the
check.

The solver reports its current node every 4,000 visits. To preserve
the exact translation unit used, the driver stops the worker on
observing a certified prefix. For printed center and radius
\(\widehat x,\widehat r\) it requires
\(0.99\widehat x-1.01\widehat r>2^{-14}\) using rational arithmetic.
The additional arithmetic assumption is standard nearest decimal
output to seven and three significant figures respectively. This
gives less than one percent relative error in each direction.
The decisive report at 80,000 visits after 18,080,080 attempted
steps had \(\widehat x=7.43866\cdot10^{-5}\) and
\(\widehat r=1.91\cdot10^{-6}\).

### Exact subdivision on tile \((10,13)\)

Use the closed intervals
\[
 A=[0,2^{-16}],\quad B=[2^{-16},2^{-15}],\quad C=[2^{-15},2^{-14}].
\]
In the table, all pressure endpoints are in units of \(1/128\),
and all warp endpoints in units of \(1/256\). Thus this tile has
\(84\le256g\le88,\ 52\le128P\le56\).
As before, only the portion with \(g\ge1/3\) needs proof.
A row marked *prefix* below is stopped when its entire indicated
region is certified. The other rows run to completion.

| Run | \(s\) | \(256g\) covered | \(128P\) covered | Visited nodes | Attempted steps |
|---|---|---|---|---:|---:|
| slices 15 | \(C\) | 84–88 | 52–56 | 46,585 | 5,705,670 |
| slices 16, prefix | \(B\) | 84–88 | 52–54 | 112,000 | 16,451,008 |
| suffix 16 | \(B\) | 84–88 | 54–56 | 17,131 | 2,294,422 |
| slices 0, prefix | \(A\) | 84–88 | 52–53 | 112,000 | 17,608,275 |
| same prefix | \(A\) | 84–86 | 53–54 | | |
| bridge 0, prefix | \(A\) | 86–87 | 53–54 | 116,000 | 20,422,210 |
| corner 0 | \(A\) | 87–88 | 53–54 | 16,663 | 2,423,990 |
| last 0 | \(A\) | 86–88 | 54–56 | 63,749 | 11,738,358 |

For the two **slices** prefixes the solver starts on the entire
tile. Write \(r_g,r_P,r_s\) for the three radii and
\(h=\max(r_g,0.72 r_P)\). The split uses \(s\) only when
\[
 r_s>\min(0.06h,\max(0.002h,0.02|s_{\rm center}|)).
\]
Otherwise it bisects the larger of \(r_g,0.72r_P\), visiting
the lower child first. In the first three generations
\(h=0.72/64,1/128,0.72/128\), respectively, each with
\(0.002h>2^{-17}=r_s\). The split coordinates, whenever subdivision
is necessary, are therefore \(P,g,P\). These comparisons have
ample strict margins. The trace checks use lower bounds on the
entire visited node. For either printed input
center \(x\) and radius \(r\), use \(x-10^{-6}-1.01r\)
as a lower bound, allowing for the same decimal output errors.

* For \(B\), the trace at 112,000 has
  \(P=0.4251709\pm0.000122\) as printed. Its lower bound exceeds
  \(54/128\), which certifies the complete lower child.
* For \(A\), the trace at 112,000 has printed intervals
  \(g=0.3377075\pm0.000061,\ P=0.4156494\pm0.000122\).
  Both lower bounds exceed \(86/256,53/128\), respectively.
  Before any such node can occur within the lower pressure child,
  the full lower warp child and the next lower pressure child
  must have succeeded. If the node is in the upper pressure child,
  the entire lower pressure child has already succeeded.
* The **bridge** run starts on
  \(86\le256g\le88,\ 53\le128P\le54\), with
  \(r_g=r_P=1/256\) and \(r_s=2^{-17}<0.002/256\).
  Its first split is in \(g\). The trace at 116,000 has
  \(g=0.3404541\pm0.000122\) as printed. Its lower bound exceeds
  \(87/256\), certifying the full lower warp child.

The driver checks these split margins and the union of closed boxes
by rational arithmetic in `audit_cover`. The three complete complementary runs start on precisely the indicated
boxes. Together with the full \(C\) run, this leaves only the stated
exception. The proof uses no unvisited parts of partially checked
trees. Counts at a prefix refer to the whole search up to its
decisive report, including any work beyond the required subtree.

Use `--part angular` or `--part warp` to replay just one calculation.
Use `--source` with any of `high`, `slices`, `suffix`, `bridge`,
`corner` and `last` to inspect the angular translation units. The
driver checks their source hashes before compiling. The warp and angular
runs together visited 1,490,494 nodes and attempted 160,396,473 steps
up to the indicated stopping tests.
