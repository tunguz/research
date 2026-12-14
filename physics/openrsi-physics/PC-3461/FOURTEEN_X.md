# Large initial \(X\) through \(14z\)

Use the [large-\(X\) theorem](THIRTEEN_X.md) on \(1/3<m<1/2\) for ordered
nonconstant regular stable half-lines with inward slope one.
In that notation
\[
 \begin{gathered}
 z=3m-1,\quad A=2m^3(1-m),\quad K=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad X^2=2m(1-m)/P,\\
 B=g^2P,\quad t=B/A,\quad V=-\log t,\quad c=\log(\widehat g/g)/V,\\
 U=\log B,\qquad h=-\tfrac12\log P .
 \end{gathered}
\]

**Computer-assisted theorem.** The projected derivative satisfies
\[
 \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\ne0
 \quad\text{if}\quad
 P\le2/9,\quad
 \left[V\le14z\quad\text{or}\quad(1024m\ge500,\ t\ge1/768)\right].
\]
In particular this covers \(X\ge3/2\) throughout \(V\le14z\)
at every angle, since \(2m(1-m)\le1/2\).
No accessibility assumption enters the limiting stable test.
The proof is outside Lean.

## 1. Reduction and bounds

By [the preceding proof](THIRTEEN_X.md) we can assume
\(t\le1/680\). If \(1024m\le500\) then
\(e^{14z}\le e^{14(3\cdot500/1024-1)}<680\),
so \(V\le14z\) already lies in that earlier result. It remains
to consider \(1024m\ge500\). Since \(e^{14z}<e^7<1100\),
both alternatives in the theorem lie in the range
\(1/1100\le t\le1/680\) after the reduction.
Then \(V\ge\log680>11/2>11z\).
As in that proof, [the exterior result](DEEP_FLOW.md) and
[the volume theorem](VOLUME_CUT.md) give \(D<4\) and allow the
restriction \(-5/16\le c\le1/4\), since
\(1/1100>81/2^{32}>2^{-48}\). The affine bound
\(\widehat g^3\le B\le t/8\) gives \(g\le t^{1/48}/2<1/2\).

Put \(m_0=125/256=500/1024\). Monotonicity gives
\[
 \begin{aligned}
 K&\le K(m_0)<.00572,\\
 .000107 &< A(m_0)/1100 \le B\le 1/(8\cdot680)<.000185,\\
 D/g&=2(1-m)(1-2m)/t\le2200(1-m_0)(1-2m_0)<27 .
 \end{aligned}
\]
Therefore \(P=B/g^2>4\cdot.000107>.0004\) and
\(g^2=B/P>.000107/.223>(1/64)^2\).
The [driver](fourteen_x.py) checks these inequalities by rational
arithmetic. It allows \(2^{-50}\) absolute error in the new
nondyadic decimal cutoffs, covering their conversion to binary64.
For exponential comparisons it squares the
[Taylor enclosure](large_x.py) at half the argument.

## 2. Cover and interval test

Use the closed boxes
\[
    (P,g,D)\in[n,n+1]/32\times[i,i+1]/64\times[j,j+1]/8
\]
with \(0\le n\le7,\ 1\le i\le31,\ 0\le j\le31\).
Keep each box whose intervals allow all three comparisons
\[
       .000107\le g^2P\le.000185,\qquad
       2gPD\le.00572,\qquad D\le27g .
\]
Test each inequality at its most favorable corner. The driver
compares the integer-product screen with rational endpoint tests.
Use the [previous grid subdivision](THIRTEEN_X.md#2-closed-covering-grid)
for every index in the refinement lists. It replaces the entire
parent by the 16 children with indices \((4n+a,2i+b,2j+d)\),
\(0\le a\le3,\ b,d\in\{0,1\}\). At level \(k\) the three
denominators are \(32\cdot4^k,64\cdot2^k,8\cdot2^k\).
The driver checks this partition at every level.

| Level | Boxes | Terminal tiles | Replaced by children |
|---|---:|---:|---:|
| Low0 | 985 | 829 | 156 |
| Low1 | 2,496 | 2,408 | 88 |
| Low2 | 1,408 | 1,279 | 129 |
| Low3 | 2,064 | 2,064 | 0 |

Use the [Low solver](THIRTEEN_X.md#3-interval-tests) with initial
angular bracket \([125/256,1/2]\) and the new input bounds of §1.
Replace the volume cutoffs by the outward interval
\(.0009\le t\le.001471\). Retain \(V\ge11z\) and \(P\le.223\).
Before taking the logarithm require lower endpoints
\(t>.0005,\ P>.0003,\ g>0\), subdividing otherwise.
The initial allowance of 10 for the negative log volume suffices
since \(V\le\log1100<8\).
Levels 0–2 use the whole enclosing range of \(t\).
At level 3 also exclude boxes for which both \(V-14z>0\)
and \(t<.001302\), by a positive interval lower bound and a
strict interval upper bound respectively. This is valid for the
union in the theorem because \(.001302<1/768\). Neither
inequality alone suffices. This last level leaves parts of
\(1/1100\le t<1/768,\ V>14z\) untested.
No other analytic test changes. In particular the affine signs,
volume inequalities, shear, regular series, fixed-direction
variation and physical propagation to the cone test are those
of the parent solver. Allow up to 1,600, 3,400, 12,000 or 70,000
splits per tile at levels 0–3 respectively. An exhausted split
budget fails that tile.

## 3. Replay

Use Python 3 with assertions enabled and Clang C++20 under the
[previous arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first command verifies the source digests of the parent
solvers and repeats the interval calculations. The second checks
the exact margins, grid and [tree counts](fourteen_x_tiles.txt)
without integration.

~~~sh
python3 -B fourteen_x.py --jobs 10
python3 -B fourteen_x.py --audit fourteen_x_tiles.txt
~~~

| Level | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Low0 | 829 | 439,013 | 143,143 | 1,985,239 | 325 | 73,384 | 146,212 | 25 |
| Low1 | 2,408 | 1,128,832 | 781,461 | 15,667,394 | 15,142 | 328,455 | 222,023 | 21 |
| Low2 | 1,279 | 2,533,553 | 2,158,712 | 78,256,239 | 92,586 | 844,739 | 330,091 | 23 |
| Low3 | 2,064 | 34,980 | 19,811 | 552,421 | 0 | 3,353 | 15,169 | 12 |
| Total | 6,580 | 4,136,378 | 3,103,127 | 96,461,293 | 108,053 | 1,249,931 | 713,495 | 25 |

The record contains exactly one row for each terminal tile.
Each leaf either failed a necessary condition or passed the
tangent test.
