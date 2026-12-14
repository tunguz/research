# Large initial \(X\) through \(13z\)

Consider ordered nonconstant regular stable half-lines with inward
slope one. Use the [axis chart](AXIS_TAIL.md)
\[
 \begin{gathered}
 1/3<m<1/2,\quad z=3m-1,\quad A=2m^3(1-m),\quad
 K=8m^3(1-m)^2(1-2m),\\
 P=P_i,\quad g=G(0),\quad D=K/(2gP),\quad B=g^2P,\quad
 X=\sqrt{2m(1-m)/P},\\
 U=\log B,\quad h=-\tfrac12\log P,\quad t=B/A,\quad
 V=-\log t,\quad c=\log(\widehat g/g)/V.
 \end{gathered}
\]
Here \(\widehat g\) is the affine jet at the same \(B,K\).

**Computer-assisted theorem.** At every \(0<K<32/729\),
\[
     P\le2/9,\qquad t\ge1/680
     \quad\Longrightarrow\quad
     \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\ne0.
\]
In particular this holds at \(X\ge3/2\) whenever \(V\le13z\)
or \(t\ge1/512\), since \(2m(1-m)\le1/2\) and
\(e^{13z}<e^{13/2}<680\). The result concerns the limiting
projection, independently of accessibility. It is outside Lean.

## 1. Inputs and margins

By [the preceding global exclusion](ELEVENTH_FLOW.md) we may assume
\(m\ge m_0=119/256=476/1024\), \(V\ge11z\). Then
[the large-\(X\) exclusion](AXIS_TAIL.md) covers
\(t\ge1/128\) at \(P\le2/9\), because \(476>449\) and
\(V\ge10z\). It remains to treat the two closed ranges
\[
      \mathrm{High}:\quad 1/256\le t\le1/128,\qquad
      \mathrm{Low}:\quad 1/680\le t\le1/256.
\]

We have \(D<4\) by [the volume theorem](VOLUME_CUT.md).
Since \(1/680>81/2^{32}>2^{-48}\), that theorem together with
[the exterior test](DEEP_FLOW.md) allows the restriction
\(-5/16\le c\le1/4\) irrespective of \(K\).
Now \(\widehat g^3\le B=At\le t/8\) yields
\[
      0<g=\widehat g\,t^c\le t^{1/48}/2<1/2.
\]
On this angular interval \(K\le K(m_0)<.0162\).
If \(t_0\le t\le t_1\), use
\[
  A(m_0)t_0\le B\le t_1/8,\qquad
  D/g=2(1-m)(1-2m)/t\le2(1-m_0)(1-2m_0)/t_0 .
\]
Write \(b,B_1,r\) for the outward bounds in the next table.
We have \(P=B/g^2>4b\), and \(g^2=B/P>b/.223\) since \(P\le2/9<.223\).

| Grid | \(b\) | \(B_1\) | \(r\) | Lower cut on \(P\) | Lower bound on \(g\) |
|---|---:|---:|---:|---:|---:|
| High | .00041 | .00098 | 20 | .0016 | \(2/64\) |
| Low | .000158 | .00049 | 52 | .0006 | \(1/64\) |

Thus \(b<B<B_1\) and \(D/g<r\). The driver checks the margins
by rational arithmetic. Every new nondyadic input threshold
allows an absolute error of \(2^{-50}\), more than
the conversion error to binary64. The shared \(t\) endpoints are dyadic.
For \(e^{13/2}\) and \(e^7\) use the
[Taylor enclosure](large_x.py) at half the argument and square
both positive endpoints.

## 2. Closed covering grid

Use initial boxes
\[
  (P,g,D)\in[n,n+1]/32\times[i,i+1]/64\times[j,j+1]/8
\]
with \(0\le n\le7,\ 0\le j\le31\), \(i\le31\) and
\(i\ge2\) on High or \(i\ge1\) on Low.
Retain a box when the coordinate intervals allow each inequality
\[
          b\le g^2P\le B_1,\qquad 2gPD\le.0162,\qquad D\le rg .
\]
The extrema are at corners. The [driver](thirteen_x.py) screens
by integer products and checks the resulting sets independently
by rational arithmetic.

For every index listed in `REFINE` replace the corresponding box
with all 16 children. The next indices are
\((4n+a,2i+d,2j+e)\), \(0\le a\le3,\ d,e\in\{0,1\}\).
At level \(k\) the spacings are
\[
         (1/(32\cdot4^k),\ 1/(64\cdot2^k),\ 1/(8\cdot2^k)).
\]
Each union of children contains all faces of its parent.
The checks require every listed parent to be present and the
terminal and replaced sets to partition each level.

| Grid and level | Boxes | Terminal tiles | Replaced by children |
|---|---:|---:|---:|
| High0 | 1,078 | 1,047 | 31 |
| High1 | 496 | 458 | 38 |
| High2 | 608 | 608 | 0 |
| Low0 | 1,302 | 1,226 | 76 |
| Low1 | 1,216 | 1,134 | 82 |
| Low2 | 1,312 | 1,287 | 25 |
| Low3 | 400 | 400 | 0 |

## 3. Interval tests

Use the [End solver](AXIS_TAIL.md#3-cover-and-solver) with initial
angular bracket \([119/256,1/2]\). Two independent 16-step
bisections enclose the possible angles, using monotonicity of
\(K(m)\) and interval bounds at each midpoint. Evaluate the
increasing \(A(m)\) at the outer endpoints. Apply the bounds of §1, the
individual \(t\) ranges and \(V\ge11z\). On Low the test of the
lower bound uses the weaker \(t\ge.00146\).
Before the logarithm and axis tests, require the interval lower
endpoints to give \(t>.0005,\ P>.0003,\ g>0\), subdividing
otherwise. All physical inputs under consideration meet these
strict inequalities.

With \(q=t^{1/4}\), \(v=t^{1/16}\), \(s=qv\), the necessary
[affine comparisons](TEN_X.md#3-interval-calculation) are
\[
 \begin{aligned}
 2(1-gs)(P-gs^3)-Ds^3&\ge0,\\
 2(1-gs)(Av-g^3)-Dg^2&\ge0,\\
 2(q-g)(Pq^3-g)-Dq&\le0\quad(g<q).
 \end{aligned}
\]
The solver also retains the initial volume test
\((6g-4)gP+P^2+2gD\ge0\).
The shear of \(P\), axis series, physical flow, fixed-direction
variation and endpoint tests are unchanged. In particular the
initial allowance 10 for the [negative log volume](WIDER_X.md#3-refinement-and-conditional-log-volume-estimate)
suffices since \(V\le\log680<7\).

When flow data do not suggest a splitting coordinate, the solver
compares the radii of the three current coordinates with weights
\((32,8,4)\) if the physical \(P\) center is below .02, or
\((4,8,4)\) otherwise. This helps reach the logarithm test on
boxes touching \(P=0\). Only the split order changes. Both closed
halves must pass, with the exact dyadic displacement checked at
every bisection. A flow attempt that has not decided the box
after 500 iterations requests subdivision. A further split at
depth 55, or more than 5,000, 7,500, 30,000 or 150,000 splits per
tile at levels 0, 1, 2 or 3 respectively, fails that tile.

## 4. Replay

Use Python 3 with assertions and Clang C++20 under the
[previous arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first command verifies the parent source digest and repeats
all interval tests. The second checks the rational margins, grid
and [recorded subdivision counts](thirteen_x_tiles.txt) without
repeating the integrations.

~~~sh
python3 -B thirteen_x.py --jobs 7
python3 -B thirteen_x.py --audit thirteen_x_tiles.txt
~~~

| Grid and level | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| High0 | 1,047 | 646,145 | 510,110 | 10,010,958 | 15,660 | 208,793 | 99,143 | 23 |
| High1 | 458 | 836,006 | 752,752 | 27,047,043 | 81,037 | 253,941 | 83,254 | 24 |
| High2 | 608 | 1,330,188 | 1,214,690 | 49,775,466 | 149,334 | 400,566 | 115,498 | 19 |
| Low0 | 1,226 | 1,106,276 | 835,239 | 13,447,536 | 7,413 | 369,907 | 176,431 | 23 |
| Low1 | 1,134 | 1,830,672 | 1,621,659 | 44,144,980 | 91,118 | 641,145 | 183,640 | 22 |
| Low2 | 1,287 | 6,418,707 | 5,934,640 | 234,729,138 | 567,023 | 2,158,907 | 484,067 | 24 |
| Low3 | 400 | 679,694 | 603,630 | 26,420,590 | 55,057 | 208,926 | 76,064 | 16 |
| Total | 6,160 | 12,847,688 | 11,472,720 | 405,575,711 | 966,642 | 4,242,185 | 1,218,097 | 24 |

The record contains one row for each terminal tile. Every leaf
either failed a necessary condition or passed the tangent test.
