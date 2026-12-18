# Small warp in the restricted pressure band

Use the normalization of [the contact problem](slope_contact.md),
\[
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad
 S=-G_{xx}(0)=2(1-g)(P-g)-D,\quad K=2gPD.
\]
The direction \(X=\partial_P+2(1-g)\partial_D\) preserves \(g,S\).
The residual \(\Phi\) is actual minus stable log-volume velocity on
a late cut.

**Computer-assisted theorem.** At every regular stable half-line on
the positive angular range, \(X\Phi\le0\) implies
\[
 g>1/32,\qquad K>15/2048,\qquad g+P+D>3/4+g^2/4.              \tag{1}
\]
Thus either \(g\le1/32\) or \(K\le15/2048\) suffices to exclude
simultaneous first- and second-derivative zeros. For \(g\le1/32\)
the [signed count](slope_degree.md) gives the actual number of
solutions for every \(S\) on the entire angular range. For other \(g\)
the initial interval \(0<K\le15/2048\) alone admits at most one
solution per pair, by the same upward crossing argument and \(XK>0\).
The constant case follows from the separate \(S=0\) rule. The
calculation is outside Lean.

## 1. Which part of the old domain is needed

The [earlier warp bound](core_graph.md) already gives \(g>1/128\)
at any failure. The [lower](band_lower.md) and [upper](band_pressure.md)
pressure results give \(1/4<P<1/2\). Use
[the first refinement](band_width.md) on every tile containing the point,
\[
 |D-f_{ij}(g,P)|<1/512.                                       \tag{2}
\]
Neither pressure result uses (1). For the angular and sum estimates in
§3 we also use the second refinement on the single tile \((1,4)\).

Cover \(1/128\le g\le1/32\) in two pieces. In each let
\(t=2^{-p-1}\) for \(p=7,6\) respectively, so \(2t\le g\le4t\).
For \(3/8\le P\le1/2\) use the unmodified polynomial coordinates
\((g,P,D-f_{0j})\) with \(j=6,7\), and the whole closed interval
\([-1/512,1/512]\) in the third coordinate. The high-pressure runs
use the same axis and derivative tests as in the first refinement.

## 2. Aligning the calculation near the affine solution

For \(1/4\le P\le3/8\), put
\[
 H=P-g/2,\qquad Y=H-1/4,\qquad s=g+P+D-C(g,Y).
\]
Use strips \(n/128\le H\le(n+1)/128\). The following inclusive index
ranges cover the required intervals since \(1/4-2t\le H\le3/8-t\).

| \(p\) | Quadratic change | Affine change |
|---|---|---|
| 7 | 31–32 | 33–47 |
| 6 | 30–34 | 35–46 |

Take \(C=0\) for the affine change. For the quadratic change use
\[
 C=\tfrac{55}{32}g^2+\tfrac{23}{8}gY+\tfrac{11}{4}Y^2 .
\]
These dyadic coefficients approximate the variation of \(g+P+D\)
near the affine data. The calculation requires no assumption about
the order of the approximation. The input box in \(s\) is centered
at \(3/4\), with radius \(1/128\) on all quadratic strips and on
the affine strip \(n=33\), and \(1/16\) elsewhere.

To verify these boxes, for each applicable \(j=4,5\) set
\[
 L(g,H)=3g/2+H+f_{0j}(g,H+g/2)-C(g,H-1/4).
\]
On a rectangle with radii \(r,v\), writing \(A,B,C_2\) for its
quadratic coefficients in \(g^2,gH,H^2\), the checker bounds
\[
 |s-3/4|\le |L-3/4|+r|L_g|+v|L_H|+
                 |A|r^2+|B|rv+|C_2|v^2+1/512
\]
using the midpoint values on the right. This follows from exact
quadratic expansion and (2). The rational check subdivides if
needed and omits only rectangles disjoint from the pressure tile.

The [axis solver](core_graph.md#2-small-warp-near-the-affine-data)
reconstructs \(P=H+g/2,\ D=s-3g/2-H+C\) before its degree-28
series at inward coordinate \(1/2\). Use the tangent \(X/512\), so
\[
 512\,\delta(s,g,H)=(3-2g-C_Y,0,1),\qquad
 512\,\delta K=2g[D+2(1-g)P].
\]
Both the Taylor coefficients and the absolute derivative bounds
use the corrected weight. We discard boxes missing
\(1/4\le P\le3/8\) or \(1/8\le D\le7/8\), using the earlier
[positive domain](slope_contact.md#6-a-polynomial-band-in-the-interior).
Every success requires a strict sign test or an exclusion under
the same arithmetic assumptions as the earlier axis solver.
Several trials with \(C=0\) near \(H=1/4\) exhausted their work
limit. The quadratic calculations in the table replace them
in full. A work limit in an accepted run fails the verifier.

## 3. A lower bound on the jet sum and angular constant

The remaining tiles have \(1\le i\le10,\ 4\le j\le7\). Exclude
\(i\ge8,j=4\) and \(i=10,j=5\) by [the upper warp table](below_warp.md).
For this calculation use \(d=f_{ij}-1/512\), except on tile
\((1,4)\) where \(d=f_{14}-1/2048\). On every whole remaining tile,
both polynomials
\[
             g+P+d-3/4-g^2/4,\qquad 2gP d-15/2048
\]
have strictly positive Bernstein coefficients in bidegree \((3,3)\).
The [checker](band_axis.py) verifies this by rational substitution.
For clarity, after mapping a tile to \([0,1]^2\), a monomial
\(u^a v^b\) contributes at index \((m,n)\) the multiplier
\[
 \binom{m}{a}\binom{n}{b}\big/\left(\binom{3}{a}\binom{3}{b}\right).
\]
This identity follows by the binomial theorem. The basis is
nonnegative and sums to one. Since \(D>d\), both inequalities
in (1) follow.

## Replay

Use Python, SymPy and C++20 Clang under the
[interval assumptions](contact_interval.md#3-tests-and-arithmetic).
The driver pins the translation units and checks complete binary
trees. The rational verification can be run alone with `--part algebra`.

~~~sh
python3 -B research/detached/general/band_axis.py --jobs 4
~~~

| Group | Roots | Nodes | Positive leaves | Excluded leaves | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| high | 4 | 44,092 | 7,158 | 14,890 | 2,145,845 | 16 |
| affine | 27 | 931,261 | 188,578 | 277,066 | 44,947,745 | 27 |
| quadratic | 7 | 678,571 | 92,103 | 247,186 | 33,135,899 | 34 |
