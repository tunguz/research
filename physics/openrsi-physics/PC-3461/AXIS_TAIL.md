# Large \(X\) beyond \(10z\)

Use the [projected stable test](D_TURNS.md) on ordered regular
nonconstant stable half-lines with unit inward slope. Set
\[
 \begin{gathered}
 1/3<m<1/2,\quad z=3m-1,\quad A=2m^3(1-m),\qquad
 K=8m^3(1-m)^2(1-2m),\\
 P=P_i,\qquad g=G(0),\qquad D=K/(2gP),\quad
 B=g^2P,\quad t=B/A,\quad V=-\log t,\quad X^2=2m(1-m)/P.
 \end{gathered}
\]
Write \(U=\log B,\ h=-\tfrac12\log P\) and
\(c=\log(\widehat g/g)/V\) for the affine jet \(\widehat g\) at
the same \(B,K\).

**Computer-assisted theorem.** The derivative
\[
      \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h
\]
is nonzero whenever
\[
   m\ge449/1024,\qquad P\le2/9,\qquad V\ge10z,\qquad
                 (t\ge1/128\ \text{or}\ V\le11z).
\]
Together with [the previous band](TEN_X.md), this gives
transversality for all \(m\ge449/1024,\ X\ge3/2\) with
\(t\ge1/128\) or \(V\le11z\), since \(2m(1-m)\le1/2\).
These results concern a subregion of the limiting section,
independent of accessibility and outside Lean.

## 1. Reduction to three grids

Retain \(P\le2/9\), \(V\ge10z\) in every row. All input ranges
include shared faces. The endpoint \(m=1/2\) is only a box boundary.

| Grid | \(1024m\) | \(t\) | Extra condition |
|---|---|---|---|
| [Previous slice](AXIS_SLICE.md) | 449–462 | \(\ge1/64\) | |
| Upper | 462–484 | \([1/64,.03]\) | |
| Lower | 449–507 | \([1/128,1/64]\) | |
| End | 491–512 | \([1/250,1/128]\) | \(V\le11z\) |

Indeed \(t\le e^{-10z}\), whose upper bound at
\(1024m=462,484,507\) is strictly less than
\(.03,1/64,1/128\), respectively. If \(t\le1/128\) and
\(V\le11z\), then \(1024m>491\) because
\(11(3\cdot491/1024-1)<\log128\). Also
\(V<11/2\) there gives \(t>1/250\).

## 2. Exact grid margins

The [volume and exterior results](TEN_X.md#1-reduction) allow the
restriction \(-5/16\le c\le1/4\) on every grid since
\(1/250>81/2^{32}>2^{-48}\).
Write \(a=D/g=2(1-m)(1-2m)/t\). The following intervals
enclose all three quantities.

| Grid | \(K\) | \(B\) | \(a\) |
|---|---|---|---|
| Upper | \([.0128,.02162]\) | \([.00157,.0034]\) | \([15/8,7]\) |
| Lower | \([.0024,.0262]\) | \([.00073,.00192]\) | \([5/8,18]\) |
| End | \([0,.00981]\) | \([.00045,.001]\) | \([0,6]\) |

Use monotonicity of \(K,A\) and \(2(1-m)(1-2m)\) on the initial
angular brackets and the ranges of \(t\). For the End bound on \(a\)
put \(y=1/2-m\), so
\[
 a\le 4(1-491/1024)y e^{11/2-33y}
    \le 4(1-491/1024)e^{9/2}/33<6 .
\]
This uses the maximum of \(y e^{-33y}\) at \(1/33\).

On Upper and Lower, use
\((2+a)g^3\le2A(m)\) from [the previous slice](AXIS_SLICE.md#1-input-bounds).
Then \(D^3\le2A(m)a^3/(2+a)\). The rational factor in the latter
estimate increases with \(a>0\). On End, use
\(g\le t^{1/48}/2<1/2\) as in [the preceding band](TEN_X.md#2-bounds-for-the-input-grid)
and \(D=ag\).
Lower bounds follow by \(P=B/g^2\), \(g^2=B/P\) and \(D=ag\).
Use \(P\le2/9<.223\) throughout.

| Grid | Lower bound on \(P\) | \(64g\) | \(8D\) |
|---|---|---|---|
| Upper | .01 | 5–25 | 1–17 |
| Lower | .003 | 3–30 | 0–34 |
| End | .0018 | 2–32 | 0–24 |

The [driver](axis_tail.py) checks these bounds by rational inequalities.
For exponentials use the Taylor enclosure for \(e^{x/2}\) and square both
positive endpoints.

## 3. Cover and solver

Take the boxes
\[
 (P,g,D)\in[n,n+1]/32\times[i,i+1]/64\times[j,j+1]/8.
\]
Use \(0\le n\le7\), with the unit intervals for \(i,j\) in the
last two columns above. Retain a box if the ranges of
\(2gPD,g^2P,D/g\) intersect all three respective intervals in §2.
Their extremes occur at corners. Check the resulting integer-product
screen independently using rational endpoints.

| Grid | Retained | Direct | Refined parents | Children |
|---|---:|---:|---:|---:|
| Upper | 340 | 325 | 15 | 240 |
| Lower | 1,139 | 1,121 | 18 | 288 |
| End | 531 | 371 | 160 | 2,560 |

The sets in `REFINE` in the driver give the full parent lists.
For each listed \((n,i,j)\), use all 16 boxes with indices
\((4n+b,2i+d,2j+f)\) on grids of spacing
\((1/128,1/128,1/16)\), where \(0\le b\le3\) and
\(d,f\in\{0,1\}\). The program checks that the tiled parents
and the direct grid partition the retained indices.

A second subdivision in the Upper and Lower grids reduces the
replay cost of a few narrow cells. For each of the following child
indices, replace that child by its 16 descendants under the same
index map. This gives spacings
\((1/512,1/256,1/32)\). The program checks both subdivision levels.

| Grid | Child indices \((n,i,j)\) |
|---|---|
| Upper | (15,15,9), (18,16,8), (28,12,7) |
| Lower | (17,10,9), (18,9,9), (18,10,9), (18,11,9), (24,8,8), (25,8,7), (25,8,8), (25,9,7), (26,8,7) |

Use the [previous solver](AXIS_SLICE.md#2-closed-grid) with the
bounds of §§1–2 as input restrictions. The initial angular bracket
is the row in §1 divided by 1024. The affine signs, initial volume
inequality, shear, axis series, fixed-direction variation, physical
flow, conditional projections and terminal cone test are unchanged.
For all three grids the initial upper bound 10 for the negative log
volume remains valid since \(V\le\log250<10\).

## 4. Replay

Use Python 3 with assertions and Clang C++20 under the
[previous arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first command checks the parent source digest and integrates the
full grid. The second checks exact margins, grid coverage, and
[tree counts](axis_tail_tiles.txt) without reintegration.

~~~sh
python3 -B axis_tail.py --jobs 6
python3 -B axis_tail.py --audit axis_tail_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper | 325 | 344,263 | 242,400 | 8,895,530 | 27,414 | 73,825 | 71,055 | 26 |
| Upper refined | 237 | 1,514,597 | 1,417,919 | 71,938,379 | 362,603 | 298,136 | 96,678 | 30 |
| Upper detail | 48 | 101,342 | 92,296 | 4,560,411 | 21,079 | 20,570 | 9,046 | 21 |
| Lower | 1,121 | 2,201,181 | 570,981 | 14,106,310 | 31,627 | 236,665 | 832,859 | 25 |
| Lower refined | 279 | 1,730,131 | 1,607,133 | 72,741,633 | 285,170 | 457,037 | 122,998 | 28 |
| Lower detail | 144 | 143,626 | 130,586 | 5,540,642 | 17,037 | 41,808 | 13,040 | 16 |
| End | 371 | 2,765,891 | 265,118 | 4,017,503 | 4,200 | 166,673 | 1,212,258 | 25 |
| End refined | 2,560 | 20,385,926 | 492,597 | 5,681,675 | 2,701 | 458,848 | 9,732,694 | 21 |
| Total | 5,085 | 29,186,957 | 4,819,030 | 187,482,083 | 751,831 | 1,753,562 | 12,090,628 | 30 |

The record contains only completed tiles of the final grid.
Each leaf either passed the tangent test or violated a necessary condition.
