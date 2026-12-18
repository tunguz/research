# Excluding contacts by the prescribed ratio

Prescribe \(0<g<1,\ S\ne0\) in the [limiting shooting problem](halfline_order.md).
Set
\[
   b=g+\frac{S}{2(1-g)},\qquad z=\frac bg,\qquad
   D=2(1-g)(P-b),\qquad K=2gPD .
\]
Throughout, a candidate is a regular stable half-line with \(X\Phi\le0\),
where \(X=\partial_P+2(1-g)\partial_D\) and \(\Phi\) is the
late-cut residual. The ratio \(z\) is fixed along this direction.

**Computer-assisted theorem.** Every candidate satisfies
\[
                  1/2<z<2,\qquad -g(1-g)<S<2g(1-g).              \tag{1}
\]
Moreover \(z>3/4\) if \(g\le1/16\), \(1/8\le g\le1/4\) or \(g\ge5/16\).
These estimates exclude simultaneous first- and second-derivative
zeros in the complementary regions. They give no assertion that
the remaining region contains any critical point.

## 1. Consequences for the prescribed data

The upper bound \(z<2\) has a consequence even **inside** (1).
By the [lower pressure proof](band_lower.md), candidates require
\(z>0\), and the [earlier warp result](below_warp.md) gives \(g<1/3\).
At \(P\downarrow b\), therefore, \(g^2b<2/27<1/8\) and
\(6g+z-4<0\). The sign is negative there and positive at the
other end by [the endpoint tests](halfline_order.md#5-a-region-of-existence-and-uniqueness).
So every candidate lies on a line of signed count one. This is the
missing implication in the [existence theorem](slope_degree.md).
A line of signed count zero has no solutions, even counting
tangencies. This argument needs the upper test alone from this note.

When \(z\notin(1/2,2)\), **every** solution on the line is strictly
upward, so the signed count is its actual count. For \(z>0\) in
this range the count is one for \(g<\alpha(z)\) and zero for
\(g\ge\alpha(z)\), where \(\alpha\) is the zero-level cap threshold.
For example the [certified thresholds](slope_degree.md#3-reproducible-enclosures)
give the complete transitions along two rays.

| Prescribed \(S\) | \(z\) | The unique transition \(\alpha(z)\) lies in |
|---|---:|---|
| \(-g(1-g)\) | \(1/2\) | \((10248778,10248780)/2^{24}\) |
| \(2g(1-g)\) | \(2\) | \((6429838,6429840)/2^{24}\) |

The \(z\le0\) rows are already covered by the lower pressure proof.
The exceptional case \(S=0\) has only the separate constant rule.

One can sharpen the upper bound on \(S\) to \(17/64\) by combining
(1) with [the pressure estimates](band_pressure.md). For \(g\le5/32\)
use \(2g(1-g)\le270/1024<17/64\). For \(5/32\le g\le7/32\)
use \(S<1/2-3g/2\), and for \(g\ge7/32\) use \(S<19/40-g\).

On the negative side, \(S\le-1/8\) would force
\[
         1/4<g<5/16,\qquad 5/16<P<3/8,\qquad z>9/17.
\]
In fact \(z>3/4\) implies \(S>-g(1-g)/2>-1/8\). For
\(g\le1/8\) already \(z>1/2\) gives \(S>-7/64\).
Thus only rows 8 and 9 of the next calculation can contribute,
and there \(P\ge3/8\) gives \(z>3/4\) too. The other pressure
bound and \(z>9/17\) follow from the same table.
Consequently every candidate satisfies
\[
              S>-(16/17)(5/16)(11/16)=-55/272>-13/64.
\]

## 2. The pressure and warp tiles

Use the [two-stage enclosure](band_width.md), [lower](band_lower.md)
and [upper](band_pressure.md) pressure bounds, and [small warp exclusion](band_axis.md).
These proofs are independent of this note. They reduce the search to
\(1/32<g<1/3,\ 1/4<P<1/2\), on the following closed tiles
\(32g\in[i,i+1],\ 16P\in[j,j+1]\).

| \(i\) | \(j\) |
|---|---|
| 1 through 6 | 4 through 7 |
| 7 through 9 | 5 through 7 |
| 10 | 6 and 7 |

Indeed \(i\ge7\) implies \(P>5/16\), and \(i=10\) gives \(P>3/8\).
The polynomial coordinate \(s=D-f_{ij}(g,P)\) satisfies
\(|s|<1/2048\) on each applicable tile.

For rational \(r\), the exact test for \(z-r\) has numerator
\[
                   B_r=(1-g)(2P-2rg)-D=2g(1-g)(z-r).
\]
The **upper** calculation uses the full closed strip on all 35
tiles, discarding a box if \(B_2<0\) throughout. It proves that no
candidate has \(z\ge2\). It can also discard \(g\le7/32,\ P\ge7/16\)
by the upper pressure proof. All **lower** calculations discard a box if \(B_r>0\) throughout. Use the following
division of the work.

| \(i\) | \(j\) | \(r\) | Proof |
|---|---|---|---|
| 1 | 4 | \(3/4\) | shifted chart in §3 |
| 2, 3 | 4 | \(1/2\) | direct interval test, group half |
| 4, 5, 6 | 4 | \(3/4\) | direct interval test, group lower |
| 5, 6, 7 | 5 | \(3/4\) | direct interval test, group lower |
| 1 through 4 | 5 through 7 | \(3/4\) | quadratic bound |
| 5 through 9 | 6, 7 | \(3/4\) | quadratic bound |
| 8, 9 | 5 | \(9/17\) | quadratic bound |
| 10 | 6 | \(3/4\) | direct interval test, group lower |
| 10 | 7 | \(3/4\) | quadratic bound |

The quadratic bounds are the [lower endpoint computation](band_lower.md#4-exact-consequences)
with the second narrowing. The same computation on row \(i=7\)
still applies at \(g=1/4\), and row 1 at \(g=1/16\). The direct
tests use the [polynomial solver](core_graph.md#1-locating-the-candidate-set)
and its physical tangent \(X\). The lower pressure proof also excludes \(P\le g+1/32\) at every warp
and \(P\le9/32\) for \(g\ge5/32\).
The remaining cuts are inherited from the same proof and §6 of
[the earlier domain](slope_contact.md#6-a-polynomial-band-in-the-interior).
Tests of \(B_r\) only discard boxes disjoint from the target.
A box touching equality must still be decided by another test.

## 3. Shifted chart on the first warp tile

On \(i=1,j=4\), use the [shifted axis calculation](band_axis.md#2-aligning-the-calculation-near-the-affine-solution)
with independent coordinates
\[
 H=P-g/2,\qquad g,\qquad u=g+P+D-C(g,H-1/4).
\]
Here the same correction polynomial can be written
\[
 C=\tfrac{31}{32}g^2+\tfrac18g(P-1/4)+\tfrac{11}4(P-1/4)^2 .
\]
Start at \(|u-3/4|\le1/64\), \(1/32\le g\le1/16\) and
\(n\le128H\le n+1\) for \(28\le n\le37\). This covers the tile
since \(28/128\le H\le38/128\). To verify the initial \(u\)
range the driver bounds all bidegree \((3,3)\) Bernstein coefficients
of \(g+P+f_{14}-C-3/4\) in absolute value by less than \(1/64-1/2048\)
using the [rational transformation](band_axis.md#3-a-lower-bound-on-the-jet-sum-and-angular-constant).
Use \(B_{3/4}>0\) for exclusion, carrying the same \(X/512\) as
in the shifted calculation. This part avoids dependence on a
direct run that reached its work limit near \(P=1/4\).

## Replay

Use Python 3.9+, SymPy and Clang C++20, with the
[interval assumptions](contact_interval.md#3-tests-and-arithmetic).
The computations are outside Lean.

~~~sh
python3 -B research/detached/general/band_lower.py --part algebra
python3 -B research/detached/general/band_ratio.py --jobs 4
~~~

The [driver](band_ratio.py) pins all four translation units. It
checks the union of the exact lower bounds and interval test
domains on all 35 tiles. Each row counts only completed trees. The solver may reject
an input at the axis without taking any flow steps.

| Group | Roots | Nodes | Positive leaves | Excluded leaves | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| upper | 35 | 143,939 | 31,080 | 40,907 | 7,103,120 | 23 |
| half | 2 | 121,198 | 10,153 | 50,447 | 6,103,583 | 22 |
| lower | 7 | 1,681,957 | 61,315 | 779,667 | 115,079,987 | 25 |
| axis | 10 | 398,356 | 31,213 | 167,970 | 19,260,375 | 30 |

The attempted uniform \(z>3/4\) test exhausted its work limit on
\((2,4),(3,4),(8,5),(9,5)\), among other trials. The first two
use the separate \(1/2\) calculations in the table. The latter
two use \(9/17\) from exact arithmetic. An exploratory \(z<5/4\)
run was stopped after reaching work limits. No incomplete tree
enters the proof.
