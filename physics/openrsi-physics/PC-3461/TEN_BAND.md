# The band between \(9z\) and \(10z\) for \(m\ge7/16\)

Consider a nonconstant regular stable shot with ordered axes
and unit inward slope. In [the preceding notation](EIGHTH_FLOW.md)
\[
 \begin{gathered}
 z=3m-1=d^2,\quad 1/3<m<1/2,\quad
 A=2m^3(1-m),\quad K=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\qquad
 B=g^2P,\quad t=B/A,\quad V=-\log t,\quad
 X=\sqrt{2m(1-m)/P},\\
 U=\log B,\qquad h=-\tfrac12\log P,\qquad
 c=\log(\widehat g/g)/V .
 \end{gathered}
\]
Here \(\widehat g\) denotes the affine jet at the same \(K,B\).

**Computer-assisted theorem.** When \(9z\le V\le10z\)
and \(m\ge7/16\),
the fixed-direction derivative
\[
               \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\ne0 .
\]
This concerns the full limiting stable section without an
accessibility hypothesis. The calculation is outside Lean.

## 1. Reductions

Use [the independent tube proof](TUBE.md) for \(m\le449/1024\)
in the stated region and [the large-\(X\) calculation](TEN_X.md)
for \(X\ge3/2\), since then \(P\le(1/2)/(3/2)^2=2/9\).
For \(X\le3/2\) and \(m\ge449/1024\) use the grids below.
Some of them extend to \(X=2\).
Throughout the region,
\[
        45/16\le 9z\le V\le10z\le5,
        \qquad .00651<t<1/16 .
\]
Since \(t>81/2^{32}>2^{-48}\), [the previous bounds](EIGHTH_FLOW.md#1-decomposition)
allow us to restrict to
\[
 -5/16<c<1/4,\qquad
 P<11/4,\quad X^2>16/99 .
\]
In both solvers use the necessary affine tests for \(q=t^{1/4}\)
and \(b=t^{5/16}\),
\[
 2(1-gb)(P-gb^3)-Db^3\ge0,\qquad
 2(q-g)(Pq^3-g)-Dq\le0\quad\text{if }g<q .
\]
The tilted solver also retains the two weaker tests with
exponent \(1/2\). All bins and parameter bounds defining the
computational cover include both endpoints.

## 2. Tilted volume

Use \(I_i=[i,i+1]\). For \(449\le n<475\), take
\[
 m\in I_n/1024,\quad X\in I_i/16,\qquad
 S=t+s_n(m-m_*),\quad S\in I_j/256,\quad
 m_*=(n+1/2)/1024 .
\]
For the grid called **turn**, \(449\le n<462\) and \(6\le i<24\).
The values of \(64s_n\), in order, are
\[
   131,127,124,120,117,113,110,107,104,101,98,95,92 .
\]
They give slopes \(s_n\) close to \(-t_D'(m_*)\), where
\(t_D=(1-2m)^2(1-m)/(2m^3)\) is the volume of the double end.
The approximation only affects efficiency.
For **tilt**, \(462\le n<475\) and \(6\le i<32\).
Use \(s_n=1\) for \(n<467\) and \(s_n=1/2\) otherwise.

With \([l,r]=I_n/1024\), put
\[
 E_-(x)=\sum_{k=0}^{31} x^k/k!,\quad
 E_+(x)=E_-(x)+\frac{x^{32}}{32!(1-x/33)},\qquad
 w=s_n/2048 .
\]
These bound \(e^x\) on \(0\le x\le5\) by the geometric tail
estimate. The true \(S\) therefore lies between
\[
 L=1/E_+(10(3r-1))-w,\qquad H=1/E_-(9(3l-1))+w .
\]
Take every integer \(j\) from \(\lfloor256L\rfloor\) to
\(\lfloor256H\rfloor\), inclusive. This covers the whole band.
Every enclosing box satisfies \(0<t<1\).

Use [the tilted tangent and physical flow](EIGHTH_FLOW.md#3-tilted-grids)
with \(\nabla t=(0,1,-s_n)\).
At fixed \(m\) the direction is \(\delta S=1\) and
\(\delta X=X(h'_{\rm aff}+c)/t\), with the usual correction for
a shear in \(X\). The derivative tested is the displayed derivative
divided by \(t\). The exact dyadic slopes are below 3 in absolute
value. Subtraction of \(m_*\) at the center is exact, the product
has magnitude below \(1/512\), and the final addition has magnitude
below one. Thus the inherited \(2^{-46}\) center allowance suffices.

For **turn**, apply the [new incoming tests](BROADER_CONE.md) at
the earlier cut of [the preceding calculation](EIGHTH_FLOW.md#4-earlier-transversality-test).
Use the row through \(d=.58\) for \(.53<d<.58\) when available,
then the row through \(d=.60\) for \(.57<d<.60\).
Require the full interval for \(d\) to lie between the bounds
of the selected row, with \(10^{-7}\) inward margins.
A violated necessary barrier excludes the state, and inclusion
in the variational cone proves transversality. The state and
tangent thresholds have the same downward allowances as in the
previous calculation. The constants defining the two exclusion
barriers have the same upward allowances. No clipped interval
is differentiated. For **tilt**, keep the original tests of the
preceding proof. In particular the quadratic incoming test
remains available beyond the range of the earlier rows.

## 3. Axis data for \(m\ge475/1024\)

Use the [refined axis solver](NINTH_BAND.md#2-finite-cover)
with two angular brackets. Write \(b_0=475/1024\) and
\(b_1=15/32\). On both brackets take \(X\le2\), so
\[
 P\ge m(1-m)/2>1/32,\quad g< i_*/64,\quad D<7/8 .
\]
The remaining bounds are as follows.

| Grid | \(m\) | \(i_*\) | Lower bound for \(\sqrt t\) | \(K\) | \(B\) |
|---|---|---:|---:|---|---|
| Bridge | \([b_0,b_1]\) | 12 | \(1/8\) | \((.014531,.016589)\) | \((.001851,.003199)\) |
| Axis | \([b_1,1/2)\) | 11 | \(2/25\) | \((0,.014539)\) | \((.000601,.003299)\) |

Apply \(g=mX\sqrt t\) with \(t\le e^{-9(3m-1)}\),
checking the upper bound at the left endpoint of each bracket.
For \(D=2m(1-m)(1-2m)X/\sqrt t\), use
\(D\le(1-2m)/\sqrt t\) with the listed lower bound on \(\sqrt t\)
from \(t\ge e^{-10(3m-1)}\). The rational exponential comparisons
also give the bounds on \(B\) by the panels below.

Consider the closed boxes
\[
 (P,g,D)\in I_a/8\times I_i/64\times I_j/8,\qquad
 0\le a<22,\quad 0\le i<i_*,\quad 0\le j<7 .
\]
Apply the [jet screening argument](EIGHTH_FLOW.md#2-axis-grids)
on each angular panel \([l,r]=I_n/1024\) for \(475\le n<480\)
on the bridge, \(480\le n<512\) on the axis grid.
Intersect the \(P\) interval with \(P\ge l(1-l)/2\), use
\(K(r)\le K\le K(l)\) and bound \(B\) by
\[
    A(l)/E_+(10(3r-1))\le B\le A(r)/E_-(9(3l-1)).
\]
Keep the box whenever some panel allows all three interval overlaps
\[
       B=g^2P,\qquad K=2gPD,\qquad K^2=4PBD^2 .
\]
This retains 86 and 122 boxes respectively.
Again use \(P\ge l(1-l)/2\) in the
input cuts after bisection refines the lower bound on \(m\).
Apply the conditions on \(t,V\), the affine tests above, and the
initial volume inequality \((6g-4)gP+P^2+2gD\ge0\).
The [pressure restriction](WIDER_X.md#3-refinement-and-conditional-log-volume-estimate),
positive-end cone and cuts after a shear of \(P\) are unchanged.
The initial upper bound 10 on the log volume deficit remains valid
since it is at most \(V\le5\) on stable shots. Near \(m=1/2\)
the inherited formula for this deficit uses \(G,L\) directly
and requires no division by the vanishing reference \(J_0\).

## 4. Replay

The [driver](ten_band.py) checks exact margins and screen
inequalities, verifies the source digests for the parent solvers,
and applies the indicated changes. It uses Python 3 with assertions
enabled and Clang C++20 with the [inherited binary64 assumptions](EIGHTH_FLOW.md#5-replay-and-consequences).
The first command evaluates every new interval test. The second
checks exact margins, coverage and the [stored counts](ten_band_tiles.txt)
without redoing the integrations.

~~~sh
python3 -B ten_band.py --jobs 4
python3 -B ten_band.py --audit ten_band_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Tangent successes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Turn | 70 | 3,436,226 | 3,372,239 | 176,437,149 | 304,986 | 1,349,770 | 63,987 | 22 |
| Tilt | 53 | 1,626,532 | 1,582,129 | 73,918,209 | 159,897 | 609,655 | 44,403 | 26 |
| Bridge | 86 | 397,924 | 338,439 | 12,222,382 | 33,571 | 106,068 | 59,366 | 31 |
| Axis | 122 | 751,832 | 631,187 | 15,422,646 | 29,045 | 227,042 | 119,890 | 28 |
| Total | 331 | 6,212,514 | 5,923,994 | 278,000,386 | 527,499 | 2,292,535 | 287,646 | 31 |

Every tile passed. The last column gives the maximum depth.
Each terminal box passed a tangent test or violated a necessary
condition for stability. The counts describe the completed grids.
All generated sources matched the ones used for the interval runs.
