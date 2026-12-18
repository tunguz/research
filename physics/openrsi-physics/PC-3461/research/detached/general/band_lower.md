# A lower pressure bound and a uniform gap from the initial warp

Use [the regular stable half-lines](slope_contact.md), with
\(0<K<32/729,\ Q_x(0)=1\) and
\[
 g=G(0),\qquad P=G_x(0)+2g(1-g),\qquad
 S=-G_{xx}(0),\qquad D=2(1-g)(P-g)-S,\qquad K=2gPD.
\]
Let \(X=\partial_P+2(1-g)\partial_D\) vary the slope at fixed \(g,S\).
The residual \(\Phi\) measures the actual minus stable log-volume
velocity at a late cut.

**Computer-assisted theorem.** On either sign of \(S\), any failure
of \(X\Phi>0\) requires
\[
 P>1/4,\qquad P-g>1/32,\qquad D<1/2,\qquad
 g+D<17/32,\qquad S>-7/32.                                    \tag{1}
\]
The warp-dependent bounds are
\[
 S+g>-1/16,\qquad S+3g/2>g^2-1/512.                            \tag{2}
\]
In particular a simultaneous first- and second-derivative zero on
the solution surface must satisfy all of these tests. We exclude a
first-derivative zero alone in the complementary regions. The proof
uses interval arithmetic outside Lean.

For any \(g,S\) there is at most one solution in the initial interval
\(P\le\max(1/4,g+1/32)\) of allowed slopes. Every crossing there is
upward by [the signed residual](halfline_order.md). If \(S\le-7/32\)
this holds on the **entire** line, so [the signed count](slope_degree.md)
gives the actual number of solutions over all angular levels. For
\(S=0\) use the separate constant rule. No uniqueness inside the
remaining region follows merely from the small width of the slope
interval.

**Exact count for \(b/g\le3/25\).** Put
\(b=g+S/[2(1-g)]\). At a failure, (2) gives
\[
 2(1-g)b>g(1/2-g)-1/512>(6/25)g(1-g),
\]
since the difference in the last inequality is concave and
positive at \(1/128\) and \(1/3\),
the endpoints from the [prior band](core_graph.md).
Thus every crossing for \(b/g\le3/25\) is upward. By the
[degree theorem](slope_degree.md) there is exactly one solution for
\(b=0\). For \(b<0\) there is exactly one if
\(g<\beta(-2(1-g)b/g)\) and none otherwise, including equality.
Here \(\beta(z)\) is the unique cap threshold on the zero-level
ray \((g,P,D)=(g,0,zg)\).
For \(0<b/g\le3/25\) there is exactly one if \(g<\alpha(b/g)\)
and none otherwise. The corresponding ray is \((g,zg,0)\).

## 1. Pressure and warp tiles

Use [the polynomial band](core_graph.md) with \(r=1/64\),
\(g_0=(2i+1)r,\ P_0=(2j+1)/32,\ x=g-g_0,\ y=P-P_0\).
In each closed tile \(|x|\le r,\ |y|\le2r\) write
\[
 D=f_{ij}(g,P)+s,\qquad
 f_{ij}=a+x(b+hx+ky)+y(c+ly).
\]
The six coefficients come from row \(12i+j\) of
[the original table](core_graph.inc), indexed from zero.
Any failure satisfies \(|s|<1/32\). In fact \(s=T_j(P)-S\)
with \(T_j\) as in [the slope localization](core_graph.md#3-exact-consequences-of-the-band).
We use the residual strip around this increasing function to cover
a whole interval of prescribed curvatures at once.

**First stage.** The lower and middle runs in the table below
establish \(P>1/8\), then \(P>3/16\), using only the old band and
[the previous upper-warp bounds](below_warp.md). A failure must
already have \(P>1/16\). When \(P\le3/16\) it also has
\(g>1/64\) by the old band theorem, and \(g<1/4\) by the
upper-warp result. At \(P\le1/8\) that result gives \(g<15/64\).
This explains the clipped endpoints in the table.

**Second stage.** We can now use the [narrower strip](band_width.md)
with \(|s|\le1/512\) for \(3/16\le P\le5/8\) and the
[upper pressure bound](band_pressure.md) \(P<5/8\).
For \(j=3\) we need only consider \(1/128\le g\le1/4\), since
\(g\ge1/4\) already requires \(P>5/16\). The upper and axis
calculations cover the needed \(g\) range, proving \(P>1/4\).
The remaining runs and the previous upper-warp theorem give the
additional pressure tests. All tested intervals include their endpoints.

| Run | \(j\) | \(g\) | \(P\) | Maximum \(\lvert s\rvert\) |
|---|---:|---|---|---:|
| lower | 1 | \([1/64,15/64]\) | \([1/16,1/8]\) | \(1/32\) |
| middle | 2 | \([1/64,1/4]\) | \([1/8,3/16]\) | \(1/32\) |
| upper | 3 | \([1/16,1/4]\) | \([3/16,1/4]\) | \(1/512\) |
| axis | 3 | \([1/128,1/16]\) | \([3/16,1/4]\) | \(1/512\) |
| bottom | 4 | \([5/32,7/32]\) | \([1/4,9/32]\) | \(1/512\) |
| extension | 4 | \([7/32,1/4]\) | \([1/4,5/16]\) | \(1/512\) |
| triangle | 5 | \([9/32,5/16]\) | \([5/16,g+1/32]\) | \(1/512\) |

For the last row start on \(5/16\le P\le11/32\) and discard
boxes with \(P-g>1/32\). The requested upper endpoint never exceeds
\(11/32\). Combining the rows, the lower bounds on \(P\) at a
failure are strict.

| Warp interval | Lower bound on \(P\) |
|---|---:|
| \(g<5/32\) | \(1/4\) |
| \(5/32\le g<7/32\) | \(9/32\) |
| \(7/32\le g<9/32\) | \(5/16\) |
| \(9/32\le g<5/16\) | \(g+1/32\) |
| \(5/16\le g<1/3\) | \(3/8\) |

These imply \(P-g>1/32\) in all cases.

## 2. The two axis tiles

On \(i=0,1,\ j=3\) the direct runs reached their 450,000-node
budget. Instead use the [small-warp solver](core_graph.md#2-small-warp-near-the-affine-data)
with independent inputs
\[
 u=g+P+D,\quad g,\quad H=P-g/2.
\]
Use \(g\) in the stated tile clipped at \(1/128\) below, and
\(n/64\le H\le(n+1)/64\) for \(11-i\le n\le15-i\).
Indeed the minimum \(3/16-g_{\max}/2=(11-i)/64\), and the
maximum \(1/4-g_{\min}/2\le(16-i)/64\).
The interval \(|u-3/4|\le1/16\) suffices because in both tiles
\[
 |a+g_0+P_0-3/4|+|1+b|r+2|1+c|r+
 (|h|+2|k|+4|l|)r^2+1/512<1/16.
\]
The interval check discards boxes missing the pressure interval
or \(|s|\le1/512\), evaluating
\(s=u-(g_0+P_0+a+x(1+b+hx+ky)+y(1+c+ly))\).
The transported variation is \(X/512\), with input components
\((3-2g,0,1)/512\).

## 3. Validated tests

The other runs use the [same polynomial flow and orientation tests](core_graph.md#1-locating-the-candidate-set)
with \(Xg=0,\ XP=1,\ Xs=2(1-g)-c-kx-2ly\). The
[driver](band_lower.py) changes the initial intervals, work and split
parameters and preliminary exclusions. It uses the [large-\(D\) tests](core_radial.md)
and [pressure tests](core_pressure.md) as well as the earlier
warp tests. The preliminary comparison to the binary64 value of
\(1/3\) cannot trigger here, since the largest warp is \(5/16\).
For both charts \(XK=2g(D+2(1-g)P)>0\) and the axis recurrence
has degree 28 at inward distance \(1/2\) in the initial coordinate.
We retain the earlier tail checks, positive-orientation cones and
[binary64 arithmetic assumptions](contact_interval.md#3-tests-and-arithmetic).
Every split requires exact center displacements and successful
tests on both children. A work limit or unproved box fails the run.

## 4. Exact consequences

At fixed \(g\) each relevant \(f_{ij}\) has
\(f_P\le c+|k|r+4|l|r<0\).
The largest allowed values of \(D,g+D,-S\) on a pressure tile
can therefore be bounded at its lower pressure endpoint \(p(g)\).
Use the larger of the tile start and the applicable lower bound in §1.
For each \(g\) interval this is a constant except at \(i=9,j=5\),
where \(p(g)=g+1/32\). With \(q\) the band width on one side, bound
the three quantities from above by
\[
 B=f_{ij}(g,p(g))+q,\qquad
 B+g,\qquad B-2(1-g)(p(g)-g).
\]
Each is quadratic in \(g-g_0\). Check both endpoints and the
vertex when concave with an interior vertex. The driver uses exact
rational arithmetic on the dyadic coefficients. It also computes
the weaker conclusions after each first-stage run, using the earlier
warp bounds \(P>5/16\) at \(g\ge1/4\) and \(P>3/8\) at \(g\ge5/16\).

| After | Tiles in rational check | \(D\) below | \(g+D\) below | \(S\) above |
|---|---:|---:|---:|---:|
| lower | 100 | \(3/4\) | \(3/4\) | \(-11/16\) |
| middle | 92 | \(5/8\) | \(2/3\) | \(-1/2\) |
| all runs | 61 | \(1/2\) | \(17/32\) | \(-7/32\) |

On the final 61 tiles the same quadratic check gives
\[
 B-2(1-g)(p(g)-g)-g<1/16,\qquad B+g-g^2<1/2+1/512 .
\]
The former yields the first inequality of (2). For the second,
\(P>1/4\) implies
\(S+3g/2>1/2+2g^2-(g+D)>g^2-1/512\).
Thus the signed count also gives the actual count whenever either
inequality of (2) fails at the prescribed \(g,S\ne0\).

**Further consequence using the second narrowing.** The expression
\(B+g-g^2-q\) is independent of \(q\). Hence whenever
\(|s|\le1/2048\) the same calculation gives
\(S+3g/2>g^2-1/2048\). Using the
[second narrowing](band_width.md) on \(1/4<P<1/2\), the
[small-warp exclusion](band_axis.md) gives \(g>1/32\), so
\[
                    S+3g/2>g^2/2>0.
\]
For the [ratio tests](band_ratio.md) we also record the exact lower
bounds \(b/g>r\) below on the remaining tiles \(1\le i\le10,\ 4\le j\le7\).
Use the first applicable row, with the pressure cuts of §1.

| Condition | \(r\) |
|---|---:|
| \(j=4,\ i<5\) | \(3/14\) |
| \(j=4,\ 5\le i\le6\) | \(2/5\) |
| \(i<5\), \(j=7\) or \(i<10,\ j\ge6\) | \(3/4\) |
| \(i<10\) | \(9/17\) |
| \(i=10\) | \(23/32\) |

Indeed \(b/g>r\) is equivalent to
\(-S-2(1-r)g(1-g)<0\). The checker takes the upper quadratic for
\(-S\) at \(p(g)\) from this section, subtracts \(3/2048\) to
replace the first width by the second, subtracts \(2(1-r)g(1-g)\)
and checks its maximum. No ratio exclusion from the flow is
needed for this table. Only these further consequences invoke
the small-warp exclusion and second narrowing. Neither enters
the pressure proof or (1)–(2).

## Replay

Run from the problem directory with Python, SymPy and Clang C++20.

~~~sh
python3 -B research/detached/general/band_lower.py --jobs 3
~~~

Use `--part` with a run name to test one group, or `--part algebra`
to check only the exact inequalities. Use `--source` with a run name
to print a translation unit after verifying its hash.
The table counts complete binary trees only.

| Run | Roots | Nodes | Positive cones | Other exclusions | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| lower | 8 | 490,520 | 67,428 | 177,836 | 26,779,863 | 22 |
| middle | 8 | 496,818 | 58,306 | 190,107 | 26,696,424 | 22 |
| upper | 6 | 429,772 | 92,030 | 122,859 | 24,521,844 | 24 |
| axis | 10 | 707,130 | 125,619 | 227,951 | 34,227,261 | 30 |
| extension | 1 | 66,955 | 10,448 | 23,030 | 4,846,124 | 21 |
| triangle | 1 | 28,327 | 2,928 | 11,236 | 2,102,145 | 19 |
| bottom | 2 | 103,314 | 7,503 | 44,155 | 6,496,148 | 19 |
| Total | 36 | 2,322,836 | 364,262 | 797,174 | 125,669,809 | 30 |

Some wider exploratory runs were stopped before completion, including
the full \(j=5\) rectangle prior to the triangular restriction.
No part of an unfinished run is used.
