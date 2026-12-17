# Upper pressure inside the quadratic band

Let \(g,P,D\) have the [unit inward normalization](slope_contact.md),
so \(K=2gPD\), \(S=2(1-g)(P-g)-D\), \(H=D+109g/256\) and
\(X=\partial_P+2(1-g)\partial_D\). The residual \(\Phi\)
is actual minus stable log-volume velocity on a late cut.

**Computer-assisted theorem.** At every regular stable half-line
with positive \(K\), failure of the strict sign \(X\Phi>0\) requires
\[
 P<1/2,\quad D>35/256,\quad H>69/256,\quad
 g+D>47/128,\quad S+g<1/2.                                  \tag{1}
\]
When \(g\le7/32\) it additionally requires
\[
 P<7/16,\qquad D>3/16,\qquad H>303/1024,\qquad S+3g/2<1/2.      \tag{2}
\]
When \(g\ge1/32\) the last inequality in (1) sharpens to
\(S+g<19/40\). In particular this forces \(S<4/9\) there.
For \(9/32\le g\le19/64\) or \(5/16\le g<1/3\), one also needs
\(P<15/32\). The proof excludes simultaneous first- and second-derivative
zeros in the complementary regions by positivity of the first
derivative alone. Its validated interval calculations are outside Lean.

In particular the [signed count](slope_degree.md) is the actual
count when \(S+g\ge1/2\) or when \(g\le7/32,\ S+3g/2\ge1/2\).
For every prescribed pair \(g,S\), there is at most one solution
in the terminal slope interval \(P\ge1/2\), with threshold \(7/16\)
allowed for \(g\le7/32\). Indeed every crossing on that interval
is strictly upwards by the [residual orientation](halfline_order.md).
Use the separate constant solution rule at \(S=0\).

## 1. Subdivision normal to the band

Use the [polynomials and coordinates](core_graph.md#1-locating-the-candidate-set)
of the slope-width proof. A possible failure has
\[
 g\in[i,i+1]/32,\quad P\in[j,j+1]/16,\quad
 D=f_{ij}(g,P)+s,\qquad |s|<1/32 .
\]
At fixed \(g,S\) the slopes move across the band with
\(Xs=2(1-g)-\partial_P f_{ij}>0\) on each tile.
The [driver](band_pressure.py) uses the same physical tangent \(X\),
degree-28 germ and interval tests as that proof. The polynomials
are reconstructed inside the Taylor algebra. No solution has to
be close to a sampled orbit to be covered.

Three groups take the full indicated closed boxes including all
endpoints. Each row in the first two groups uses \(0\le i\le10\).

| Group | \(j\) | \(\lvert s\rvert\) at most | Extra condition |
|---|---|---|---|
| upper | 10, 11 | \(1/32\) | \(H\le1/4\) |
| middle | 8, 9 | \(1/32\) | \(H\le1/2\) |
| lower | 7 | \(1/512\) | \(0\le i\le6\) |

The [pressure bounds](core_pressure.md) give the two conditions
on \(H\), since the pressure is at least \(5/8\) and \(1/2\)
respectively. They also exclude every \(P\ge3/4\). Thus the first
two groups prove the uniform cut \(P<1/2\) using only previous
results. The lower group uses the
[first narrowing of the band](band_width.md) on \(j=7\).
It gives \(P<7/16\) in the stated warp range.

Throughout we can discard boxes missing \(H\ge13/64,\ S\le1,\ D\ge1/8\)
and \(g\ge1/128,\ g+D\ge15/64,\ g+P+D\ge183/256+2g^2/3\)
by the pressure and [polynomial band](core_graph.md) estimates.
The physical enclosure of \(D\) is intersected with \([1/8,7/8]\)
by the same estimates and [the large radial bound](core_radial.md).
As before, intersections on a stable reference solution do not
constrain the varied slope by differentiation of an inequality.
Every split checks its exact dyadic centers and both children must
pass. Reaching a work or depth limit with no proof fails the run.

## 2. Two further angular calculations

For \(i=18,20\) take \(g\in[i,i+1]/64\), \(P\in[15/32,1/2]\).
The [upper warp result](below_warp.md) leaves only
\(675/16384<K<K_e<0.04388929\) here.
Use its [angular coordinates](below_warp.md#a-direct-angular-calculation)
with \(c_*\) the binary64 literal \(0.0438893\).
The input interval \(0\le s=c_*-K\le1/256\) covers these levels,
since \(c_*-1/256<675/16384\). This \(s\) replaces the polynomial
displacement for this calculation only. Reconstruct
\(D=(c_*-s)/(2gP)\) inside the Taylor model, with
\(Xs=-(K/P+4gP(1-g))\). All validated tests, including the degree-24
series at \(3/8\), are exactly those of the upper warp solver.
The program changes the initial intervals and work budget. The
old polynomial table in that translation unit is unused. Both
trees finish in full. The preceding pressure and warp results
already cover \(P\ge1/2\) or \(g\ge21/64,\ P\ge15/32\).

## 3. Exact endpoint bounds

For each remaining tile let \(p=(j+1)/16\), except that
\(p=15/32\) on \(i=10,j=7\) by §2. Write
\(w_j=1/32\) if \(j=1,2\) and \(w_j=1/512\) if \(j\ge3\).
Here the latter choice uses only the first narrowing of the band.
In each tile \(\partial_P f_{ij}<0\) by bounding the linear derivative
at the corners. The slope-width comparison therefore gives
\[
 D>d_{ij}(g)=f_{ij}(g,p)-w_j,\qquad
 S<2(1-g)(p-g)-d_{ij}(g).                                    \tag{3}
\]
This uses the right edge of each tile separately and is unaffected
by jumps in \(f\) between tiles. Both bounds are quadratic in \(g\).
The rational computation checks extrema at both endpoints and at
the critical point when interior.

For \(1/128\le g\le1/4\) and \(1\le j\le6\), these checks give
\(D>3/16,\ H>303/1024,\ g+D>47/128,\ S+3g/2<1/2\).
They suffice through \(g=7/32\). For \(7/32\le g\le1/4\) the
remaining tile \(i=j=7\) gives \(D>35/256,\ H>69/256,\ g+D>47/128\)
and \(S+g<1/2\) by the same test.
The old cuts \(P>1/16,\ g>1/128\) exclude the other lower tiles.

For \(g\ge1/4\), [the warp proof](below_warp.md) gives
\(P>5/16\), and \(P>3/8\) if \(g\ge5/16\). This leaves
\(i=8,9\) with \(j=5,6,7\) and \(i=10\) with \(j=6,7\).
Apply (3) on these eight tiles, stopping at \(g=1/3\)
on the last row. The same quadratic extrema give
\(D>35/256,\ H>69/256,\ g+D>47/128,\ S+g<1/2\).
On all tiles with \(i\ge1\), a separate check of the maximum in
(3) after adding \(g\) yields \(S+g<19/40\). Now
\(19/40-1/32=71/160<4/9\).
Larger \(g\) is covered by the earlier strict sign proof.

## 4. Angular exclusions at the upper pressure edge

The following bounds also hold at any nonpositive crossing.
Apply every applicable row.

| Warp | Pressure | Necessary angular bound |
|---|---|---|
| all | \(P\ge7/16\) | \(K>81/2048\) |
| \(g\ge1/4\) | \(P\ge7/16\) | \(K>675/16384\) |
| \(g\ge9/32\) | \(P\ge7/16\) | \(K>173/4096\) |
| \(g\ge5/16\) | all | \(K>173/4096\) |

Indeed for \(P\ge7/16\) only \(j=7,\ i=7,\ldots,10\)
need be checked by (1) and (2). For \(g\ge5/16\) we already need
\(P>3/8\) by [the warp proof](below_warp.md), so add \(i=10,j=6\).
On these five tiles use \(u=32g-i,\ v=16P-j\) in \([0,1]\).
The first narrowing of the band gives
\[
 K>\frac{(i+u)(j+v)}{256}
 \left(f_{ij}\left(\frac{i+u}{32},\frac{j+v}{16}\right)
             -\frac1{512}\right).
\]
Expand the right side as \(\sum c_{ab}u^av^b\). For each
\(0\le r,s\le3\), the rational checker verifies that
\[
 \sum_{a\le r,\,b\le s} c_{ab}
 \frac{\binom ra\binom sb}{\binom3a\binom3b}
\]
exceeds the required constant. These are the tensor Bernstein
coefficients of degree three in each coordinate, since
\(u^a=\sum_{r\ge a}\binom ra\binom3r u^r(1-u)^{3-r}/\binom3a\).
The Bernstein basis is nonnegative and sums to one.

## Replay

Use Python, SymPy and C++20 Clang with the inherited
[binary64 assumptions](contact_interval.md#3-tests-and-arithmetic).

~~~sh
python3 -B research/detached/general/band_pressure.py --jobs 3
~~~

Use the part selector to replay one group or the rational inequalities
alone. Source digests are checked before compilation. The counts below
include both internal nodes and leaves.

| Group | Tiles | Nodes | Positive cones | Exclusions | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| upper | 22 | 133,804 | 13,152 | 53,761 | 7,285,099 | 22 |
| middle | 22 | 741,418 | 69,820 | 300,900 | 44,279,967 | 31 |
| lower | 7 | 258,205 | 35,354 | 93,752 | 14,920,885 | 21 |
| angle, 18 | 1 | 136,213 | 13,847 | 54,260 | 11,775,678 | 23 |
| angle, 20 | 1 | 160,287 | 9,181 | 70,963 | 20,931,305 | 30 |

An attempted wider check using the raw polynomial coordinates on
the whole tile \(i=10,j=7\) reached 400,000 nodes near
\(g=0.312706, P=0.444328\). The \(i=j=7\) trial
on \(|s|\le1/512\) also reached 400,000 nodes near
\(g=0.236023,P=0.449646\). Neither budget exhaustion establishes
a derivative zero. Only the completed trees in the
table enter the proof.
