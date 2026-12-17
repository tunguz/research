# Narrow slope and angular intervals for nonpositive crossings

On the [regular stable half-lines](slope_contact.md) with free
\(0<K<32/729\), use
\[
  S=2(1-g)(P-g)-D,\quad K=2gPD,\qquad X=\partial_P+2(1-g)\partial_D.
\]
Call a point a candidate if it is a regular stable solution with
\(X\Phi\le0\). This includes every simultaneous zero of \(XF,X^2F\)
on the signed stable surface, since the late-cut residual \(\Phi\)
is locally a positive multiple of \(F\).

**Computer-assisted theorem.** At fixed \(g,S\) all candidates are
contained in a computable slope interval of length less than \(1/1600\).
Their angular constants are contained in an interval of length less
than \(1/3000\). The intervals need not contain all upward crossings.
These diameter estimates give no lower bound on the separation of
distinct solutions, so they do not settle uniqueness.

## 1. Two successive enclosures

Use the [closed tiles and coefficients](core_graph.md#1-locating-the-candidate-set).
For \(q=1/32,\ x=g-(i+1/2)q,\ y=P-(2j+1)q\) take
\[
 |x|\le q/2,\qquad |y|\le q,\qquad
 f_{ij}=a+x(b+hx+ky)+y(c+ly),\qquad s=D-f_{ij}.
\]
The [previous enclosure](slope_contact.md#6-a-polynomial-band-in-the-interior)
gives \(|s|<q\) on every tile containing a candidate. The new bounds
apply on each of the indicated closed tiles, including both sides of
every common edge in the indicated ranges.

| Stage | Pressure tiles \(j\) | Closed intervals tested in \(\lvert s\rvert\) | Conclusion |
|---|---|---|---|
| Outer | 3 through 9 | \([1/512,1/32]\) | \(\lvert s\rvert<1/512\) |
| Inner | 3 | \([5/8192,1/512]\) | \(\lvert s\rvert<5/8192\) |
| Inner | 4 through 7 | \([1/2048,1/512]\) | \(\lvert s\rvert<1/2048\) |

Both stages use \(0\le i\le10\), omitting \(i\ge8,j<5\)
and \(i=10,j<6\). Indeed the [earlier upper warp estimates](below_warp.md)
already exclude their closed rectangles, including their upper
pressure endpoints. The strict cut \(g<10921/32768\) suffices for
the last row. For these statements on individual tiles we need
no new pressure estimates. Separately, the [lower](band_lower.md)
and [upper](band_pressure.md) covers imply \(1/4<P<1/2\) globally.
They use at most the outer stage, so the \(1/2048\) bound then
holds at every candidate.

The [driver](band_width.py) generates the [earlier solver](core_graph.py)
in independent variables \(g,P,s\). It reconstructs \(D=s+f_{ij}\)
in the degree-28 axis calculation, with
\[
       Xg=0,\qquad XP=1,\qquad Xs=2(1-g)-c-kx-2ly .
\]
In addition to the original tests we use the bounds from the
[previous enclosure](slope_contact.md#6-a-polynomial-band-in-the-interior)
on \(g,D\), its restriction at \(g\le1/64\), the two pressure
omissions above and its three lower angular bounds at
\(g\ge15/64,1/4,9/32\), respectively. These are necessary tests
on candidate data. They do not constrain neighboring stable shots
with positive derivative. Each success excludes a candidate or
proves strict positive orientation. A failed enclosure requires
both child boxes to pass. Exhausting the work limit fails a run.

## 2. Passing across tile boundaries

Fix a common warp row for the two points, choosing either at a
boundary. The [previous slope bound](core_graph.md#3-exact-consequences-of-the-band)
gives \(\Delta P<1/24<1/16\). Hence the endpoints are on the same
or adjacent pressure tiles. Put
\[
 T_j(P)=2(1-g)(P-g)-f_{ij}(g,P),\qquad
 r_j=2(1-g_+)-c-|k|q/2-2|l|q,
\]
where \(g_+=\min((i+1)q,10921/32768)\). Then
\(T'_j\ge r_j>0\) and \(|T_j(P)-S|=|s|<w_j\) for the applicable
one-sided width \(w_j\). If the new fit at \(y=-q\) minus the old
fit at \(y=q\) is \(d+ex+vx^2\), bound the downward jump of \(T\)
by \(J=\max(0,d+|e|q/2+\max(v,0)q^2/4)\). Integrating on each
piece gives
\[
 \Delta P<\frac{2w_j}{r_j}\quad\text{or}\quad
 \Delta P<\frac{w_{j-1}+w_j+J}{\min(r_{j-1},r_j)}
\]
respectively. Both upper bounds are below \(1/400\) for the
outer stage and \(1/1600\) for the inner stage, checked exactly
with rational arithmetic. The check omits \(i=10,j=9\) since
\((5/16)^2(9/16)>7/128\) violates the necessary volume bound.
To locate the interval, intersect the earlier slope enclosure
with the tile intervals given by the quadratic tests and take
their interval hull, using the pressure cuts. This needs no integration.

Along the segment between the slopes, \(K\) increases with \(P\).
Using \(g<1/3\) and \(K<32/729\) gives
\[
  0<XK=K/P+4g(1-g)P
       \le(32/729)/P+8P/9<8/15.
\]
The last inequality follows by convexity and checking \(3/16,1/2\).
Thus \(\Delta K<1/3000\). The same computation applies to the
interval hull after cutting to the physical angular range.

## Replay

Use Python 3.9+, SymPy and C++20 Clang under the
[interval and Taylor assumptions](contact_interval.md#3-tests-and-arithmetic).
These are computer-assisted calculations outside Lean.

~~~sh
python3 -B research/detached/general/band_width.py --jobs 4
~~~

The driver checks the source hashes, the rational comparisons,
the tile partition and the complete tree identities. Each tile
has two roots, one for each sign of \(s\).

| Group | Tiles | Nodes | Positive leaves | Excluded leaves | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| outer | 70 | 1,468,804 | 0 | 734,472 | 60,498,550 | 23 |
| inner | 40 | 1,801,564 | 1,256 | 899,566 | 90,864,591 | 28 |
| fine | 8 | 405,304 | 0 | 202,660 | 23,042,428 | 19 |

The fine group replaces the inner calculation in full on
\((7,5),(7,6),(8,5),(8,6),(8,7),(9,6),(9,7),(10,6)\).
It uses the same closed intervals and tests with different splitting
weights and work limit. Three earlier inner trials reached their
limits. No partial tree contributes to the table. Use `--part`
with a group name or `algebra` to check individual parts, or
`--source` with a group name to inspect the generated translation unit.
