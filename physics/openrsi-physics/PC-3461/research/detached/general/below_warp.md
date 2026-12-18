# Positive slope derivative below one third

Use the [regular stable half-line](slope_contact.md#5-a-smaller-search-entirely-at-positive-angular-constant)
with
\[
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad D=K/(2gP),\quad
 K=k(m)=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2 .
\]
Let \(X=\partial_P+2(1-g)\partial_D\) fix \(g\) and
\(S=-G_{xx}(0)=2(1-g)(P-g)-D\).
The residual \(\Phi\) is actual minus stable log-volume velocity on a late cut.

**Computer-assisted result.** For either sign of \(S\), each row
implies \(X\Phi>0\). Hence it excludes simultaneous first- and
second-derivative zeros by the first derivative alone. Every interval
in the table includes its stated endpoints.

| Warp \(g\) | Pressure \(P\) | Angular constant \(K\) |
|---|---|---|
| \(10921/32768\le g\le1/3\) | all | all |
| \(341/1024\le g\le1/3\) | \(P\le13/32\) or \(P\ge7/16\) | all |
| \(21/64\le g\le1/3\) | \(P\ge15/32\) | all |
| \(5/16\le g\le1/3\) | \(P\le3/8\) | all |
| \(9/32\le g\le1/3\) | all | \(K\le675/16384\) |
| \(1/4\le g\le1/3\) | \(P\le5/16\) | all |
| \(1/4\le g\le1/3\) | all | \(K\le5/128\) |
| \(15/64\le g\le1/3\) | \(P\le5/32\) | all |
| \(15/64\le g\le1/3\) | all | \(K\le1/32\) |

Combine these rows with the
[proof for \(g\ge1/3\)](interior_corner.md).
At \(S=0\) use the separate constant solution and
[its derivative](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).
For fixed \((g,S)\) the angular constant increases with \(P\).
Thus any connected interval covered by these tests admits at most
one stable solution by the [oriented crossing rule](slope_degree.md).
No count over a gap in the tested pressure range follows.
The proof uses interval arithmetic outside Lean.

## A narrower search in \(D\)

For any remaining nonpositive derivative with \(g\ge1/4\), the table
forces \(P>5/16\), \(K>5/128\) and hence \(m<25/64\) since
\(k(25/64)<5/128\). Then
\[
             \frac{105}{1024}<D<\frac{9}{32}.
\]
Indeed \(D=K/(2gP)<(32/729)/(2(1/4)(5/16))<9/32\).
Write \(t=g^2P/(2m^3(1-m))\). Split \(256m\) at 88, 90 and 96.
On the resulting four intervals, the volume bound and the
[regular-axis table](halfline_interval.md#3-regular-axis-interval-coverage)
give \(t\le j/32\) with \(j=32,26,22,14\), respectively.
The upper endpoints \(h=88,90,96,100\) of the four intervals
yield
\[
 D=2g(1-m)(1-2m)/t>
 \tfrac12(1-h/256)(1-h/128)\,32/j\ge105/1024
\]
using intervals open at their upper ends. If \(g\ge9/32\)
the table further forces \(m<3/8\).

## The initial tiling

By the [prior reductions](slope_contact.md#5-a-smaller-search-entirely-at-positive-angular-constant),
an outstanding case must have \(P,D\ge1/512\), \(D\le13/8\),
\(P+D\ge1/4\), \(g^2P<7/128\) and \(K\le K_e<0.04388929\).
Take the following closed tiles
\[
 (31-i)/64\le g\le (32-i)/64,\qquad
 j/32\le P\le (j+1)/32 .
\]
Use \(10\le i\le16\) and all integers \(j\ge0\) with
\((31-i)^2 j<7168\). This covers the required pressure range by
the strict bound on \(g^2P\). In row 10 only the part with
\(g\le1/3\) is needed.

Use the [quadratic change of variables and its derivative](interior_warp.md#cover-in-the-initial-jets)
with row \(32(i-10)+j\), indexed from zero, of the
[coefficient table](below_warp.inc). These dyadic coefficients
come from local polynomial fits to approximate shooting data. Their
accuracy plays no role in validity. For \(D=s+f(g,P)\) the program
checks \(0<f<1\) on the full tile. The interval \(-1\le s\le2\)
therefore covers the required \(D\) range. Only values are intersected
with \([0,13/8]\). The input series and all derivative tests keep
the full variation with
\[
 Xg=0,\quad XP=1,\quad Xs=2(1-g)-f_P,\qquad
 XK=2g(D+2(1-g)P)>0 .
\]

The ordinary calculation on row 10 covers \(j<12\) and \(j\ge15\).
In all other pressure slots use an upper bound \(K\le c\) with
\[
 c=\min(c_*,q/16384),\qquad c_*=\text{the binary64 literal }0.0438893 .
\]
The driver checks \(K_e<c_*<720/16384\), so \(q=720\) covers all
required angular levels. Also \(k(3/8)=675/16384\).
The table specifies the angular bound in each pressure slot.

| \(i\) | \(j\) | \(q\) |
|---|---|---|
| 10 | 12 through 14 | 675 |
| 11 | 0 through 11 | 720 |
| 11 | 12 through 17 | 675 |
| 12, 13 | 0 through 9 | 720 |
| 12, 13 | all larger covered \(j\) | 675 |
| 14, 15 | 0 through 9 | 720 |
| 14, 15 | all larger covered \(j\) | 640 |
| 16 | 0 through 4 | 720 |
| 16 | 5 through 31 | 512 |

If the interval lower endpoint of \(P\) is positive, intersect
the value of \(D\) with \([0,1]c/(2gP)\). Intersect the value of
\(K\) with \([0,c]\) and with the same
[mean value enclosure](interior_warp.md#sharper-volume-test-for-the-lower-tiles)
as in the previous cover. All calculations use the necessary
axis volume bound, in both direct and centered forms
\[
 K\ge P^2(4g-6g^2-P)
   =32/729-(P-4/9)^2(P+2/9)-6(g-1/3)^2P^2 .
\]

## A direct angular calculation

In row 10, slots \(j=12,13,14\), also use the
[angular deficit variable](interior_warp.md#direct-angular-chart)
\[
 s=c_*-K,\qquad D=\frac{c_*-s}{2gP},\qquad
 Xs=-\left(\frac{c_*-s}{P}+4gP(1-g)\right).
\]
Take the full interval \(0\le s\le1/256\).
Since \(c_*-1/256<675/16384\), this covers all levels left by
the corresponding ordinary tiles. The program checks only the
part with \(K\ge675/16384\), imposes \(3g\le1\), and removes
the old restriction on the sign of \(S\).
For each slot use the closed interval
\[
 2^{-b}\left[\lfloor 2^b/3\rfloor-1,\ \lfloor 2^b/3\rfloor+1\right]
\]
in \(g\), with \(b=12\) for \(j=12,14\) and \(b=15\) for \(j=13\). All include \([10921/32768,1/3]\).
The driver checks the binary64 floor against the integer quotient.
The interval endpoints are dyadic and every angular tile must finish
in full. A wider trial with \(b=12\) in slot 13 reached its
95,000-node budget near \(g=0.333286,\ P=0.427914\).
This test leaves open the part of that slot below \(10921/32768\)
and above the ordinary angular cutoff. The budget failure gives
no evidence of an actual derivative zero.

## Interval tests and replay

Use the unchanged [warp tests](interior_warp.md#tests-on-each-box)
including the [stronger volume bounds](interior_warp.md#sharper-volume-test-for-the-lower-tiles).
In particular use the upper bound for \(g^2P\) from the verified
[regular-axis rows](halfline_interval.md#3-regular-axis-interval-coverage),
the degree-24 regular germ at inward coordinate \(3/8\),
the polynomial flow and the same incoming and positive-end cones.
The moving angular constant is included in the variation and the
reference chart is frozen during differentiation. The maximum
step is \(1/4\) with a trial cap of 480 steps. Every step must
pass the inherited tail and error checks. The two ordinary
subdivision strategies differ only in how they choose the next
coordinate and in their budgets, apart from the stated angular
restriction and value intersections. All splits check exact
displacements of dyadic centers. Budget exhaustion fails the tile.

Run from the problem root with Python 3.9+ and a C++20 compiler.
The [driver](below_warp.py) pins the three translation units by
SHA-256. It requires a successful exit and a full binary tree on
every tile. It ignores progress lines when checking success.
The first command runs every tile. The second tests a small sample.

~~~sh
python3 -B research/detached/general/below_warp.py --jobs 4
python3 -B research/detached/general/below_warp.py --sample
~~~

| Row | Tiles | Nodes | Positive cones | Exclusions | Trial steps | Maximum depth |
|---|---:|---:|---:|---:|---:|---:|
| 10 | 20 | 178,994 | 14,676 | 74,831 | 20,122,224 | 30 |
| 11 | 18 | 298,894 | 36,253 | 113,203 | 21,009,744 | 32 |
| 12 | 20 | 208,098 | 29,763 | 74,296 | 14,084,662 | 27 |
| 13 | 23 | 265,575 | 33,282 | 99,517 | 17,491,777 | 29 |
| 14 | 25 | 245,353 | 36,289 | 86,400 | 16,405,639 | 27 |
| 15 | 28 | 295,006 | 40,276 | 107,241 | 19,441,073 | 29 |
| 16 | 32 | 146,140 | 24,655 | 48,431 | 8,631,519 | 27 |
| Total | 166 | 1,638,060 | 215,194 | 603,919 | 117,186,638 | 32 |
