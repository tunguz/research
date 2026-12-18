# Order four at small angular constant

The two apparent mergers in the [numerical search](four_search.md)
are real. Each annihilates a maximum and a minimum **on a slice**
of fixed angular constant. The derivative transverse to that slice
is strictly negative in both regions. Neither merger, nor the
[asymmetric saddle](tilt_search.md), is on a detached component.

## Scope of the proof

Normalize the sum of inward volume slopes to one, put
\(a=1-h\) for the left slope, and write
\[
 g=G_L,\quad k=4096K,\qquad
 J=\tfrac32 F_1=\log K-\sqrt2\log K_{\rm aff}-\log(ah).
\]
Use the sign of \(W=G_{xxx}/G\) at the left axis oriented inward.
The following are computer-assisted results outside Lean.

**Theorem.** There is a regular graph of negative left sign over
\(A\cup B\) and a regular graph of positive left sign over \(C\cup D\),
with the following closed ranges in \(g\) and ranges in \(k\).
Notation \([i,j]/d\) means \([i/d,j/d]\).

| Region | \(g\) | \(k\) | Result |
|---|---|---|---|
| \(A\) | \([5,9]/32\) | \((0,8]\) | One stationary point, a saddle |
| \(B\) | \([544,640]/4096\) | \([1600,1608]/512\) | \(kJ_k<-2/5\) |
| \(C\) | \([1536,1568]/8192\) | \([12789,12791]/512\) | \(kJ_k<-11/10\) |
| \(D\) | \([12416,12417]/65536\) | \((0,12789/512]\) | \(kJ_k<0\) |

Both have order four everywhere. Their reflected images satisfy the
corresponding conclusions with the axes exchanged. Each reaches
arbitrarily small positive \(K\), so the [small-level circle theorem](../../../CC_ORDER_FOUR.md)
places each on a component whose closure meets Kerr. There are **no
local maxima on the full matching surface at any of these points**.
The statement includes points at the artificial boundaries of the
rectangles, where the graphs extend locally in both directions.

This constructs specific solutions and proves uniqueness in explicit
neighborhoods of their trajectories. Other solutions with the same
\((g,K)\) have not been excluded. In particular the interval
\(0<K\le 1/512\) in row \(A\) is the extent of one graph. Its
projection onto the angular axis cannot be counted as an exclusion
of the whole order-four locus at those levels.

### One saddle on the negative graph

In \(A\) put \(A_0=[3/16,15/64]\times[3/4,3/2]\). The verifier
proves \(J_{gg}>0,\ J_{kk}<0\) on \(A_0\). It proves \(J_g<0\)
on the left edge, \(J_g>0\) on the right edge, \(J_k>0\) on
the bottom edge and \(J_k<0\) on the top edge using the adjacent
closed cells. Everywhere else in \(A\) at least one of the two
first derivatives has definite sign.

For each \(k\) in the smaller rectangle there is exactly one
\(g=g_*(k)\) with \(J_g=0\). Along this curve,
\[
 \frac{d}{dk}J_k(g_*(k),k)=J_{kk}-J_{gk}^2/J_{gg}<0 .
\]
The two edge signs therefore give one zero, with indefinite Hessian.
At this saddle \(K\simeq0.00025278035636\). The identification with
the independent high-precision certificate is checked below.

### Two folds of the slice critical curves

Use the following boxes, each on its specified graph.

| Box | \(g\) | \(K\) |
|---|---|---|
| \(B_0\subset B\) | \([544,576]/4096\) | \([1605,1606]/2^{21}\) |
| \(C\) | \([1536,1568]/8192\) | \([12789,12791]/2^{21}\) |

In each box there is exactly one \(K_c\) in the indicated open
angular interval where the number of slice critical points changes.
Over the full width of that box in \(g\), the exact numbers are

| Level in the box | Slice maxima | Slice minima | Stationary inflections |
|---|---:|---:|---:|
| \(K<K_c\) | 1 | 1 | 0 |
| \(K=K_c\) | 0 | 0 | 1 |
| \(K>K_c\) | 0 | 0 | 0 |

To see this, put \(f=J_g\). The tests give
\(f_{gg}>0,\ f_k>0\), with \(f_g<0\) on the left and \(f_g>0\)
on the right. At both ends in \(g\), \(f\) is positive on the
bottom edge, hence throughout the side. At the bottom it is
negative somewhere in the interior. At the top it is everywhere
positive. Its unique minimum in \(g\) therefore rises strictly
through zero. At the crossing, \(f=0\) can be solved for \(k\)
as a function of \(g\), with first derivative zero and second
derivative \(-f_{gg}/f_k<0\). This is an ordinary fold. The two
roots below it, in increasing \(g\), give a maximum and a minimum
of \(J\) on the slice. On either critical curve the derivative
of \(F_1\) with respect to \(\log K\) is \(2kJ_k/3\), strictly
negative even in the limit at the merger.

Thus the two numerical candidates near \(0.00076568\) and
\(0.00609873\) each have a rigorous local counterpart. These
counts concern extrema of the comparison along a family. They
do not count horizon solutions at fixed slopes.

## The matching charts

Use the [regular cap and proper-distance equations](hessian_census.md#1-a-two-ended-constraint-system)
with unit inward slope at each end. At one cap with data
\((g,p,D_0)\), take
\[
 K=2gpD_0,\quad G_x(0)=p-2g(1-g),\quad
 G_{xx}(0)=D_0-2(1-g)(p-g).
\]
For the negative sign solve for \(D_L\) and put \(p_L=K/(2gD_L)\).
For the positive sign solve for \(p_L\) and put \(D_L=K/(2gp_L)\).
The other four unknowns are \(g_R,p_R,D_R,\tau\). Here \(\tau\)
corrects the last left time step. Integrate the cap series to
\(t=Q/Q_x^2=1/r^2\), with \(r=16\) on the left and \(10\) on the
right. Continue in distance \(ds=dx/q,\ q=\sqrt Q\), with state
\[
 Y=(G,A,r,u,v)=(G,qG_x,Q_x/q,q^2G_{xx},-q^3W).
\]
At each subsequent step carry two scale increments by integrating
\(q'=rq/2,\ x'=q\) with starting data \((1,0)\). Compose these
increments by multiplying the scale and adding the length increment
times the previous scale. At the join require
\[
                Y_L=\operatorname{diag}(1,-1,-1,1,-1)Y_R .
\]
There are 80 additional five-component unknowns, one per interior
mesh node including the two cuts, and a propagation equation at
each. This gives 405 equations in 405 unknowns. All steps except
the last left step have fixed binary64 times. The two nominal mesh
times are each greater than six. A signed last step larger than
\(-1\) is allowed. If negative, truncate the preceding trajectory at
the join, since the last integration retraces it by uniqueness.

**The two angular constants agree.** In the proper-distance variables,
with primes denoting \(s\) derivatives, set
\[
 P=2G(1-G)+rA+u-A^2/G,\quad
 {\cal K}=G\{P(P''+rP'/2)-(P')^2\}-2G^2P^2+P^3 .
\]
This is the [conserved scalar](hessian_census.md#1-a-two-ended-constraint-system).
It extends polynomially across \(G=0\). To check by expansion, set
\(B=GP,\ U=GB'-AB,\ T=GU'-2AU+rGU/2\).
Then \(BT-U^2+B^3-2G^3B^2\) is divisible by \(G^3\), with
quotient \({\cal K}\) of derivative zero along the five equations.
Substituting \(A=G_x Q_x/r,\ u=Q_x^2G_{xx}/r^2,\ v=-Q_x^3 W/r^3\)
at a unit cap gives the limit \(2gpD_0\). The scalar is unchanged
by reversing orientation. The [exact expansion](four_analytic.py)
checks divisibility, conservation, reflection, cap evaluation and the
nodal differential equation below. Thus \(2g_Rp_RD_R=K\). Since \(p_R,D_R>0\)
on the verified tube, we obtain \(g_R>0\) whenever \(K>0\).

On each cap the checker verifies \(Q_x>0\), \(G<1\), the strict
sign of \(Q_x^3 W\), and either \(G>0\) on the left or
\(Q_xG_x>0\) on the right. The preceding identity then gives
positive \(G\) on the right. The interior steps verify \(0<G<1\).
The scale remains positive by its linear equation. Also \(P>0\)
since it starts positive and \({\cal K}\le0\) at any interior zero.
These are regular matches of the physical system. The extension
through \(k=0\) is used only in the estimates.

**Order.** The code counts sign changes of \(v\) separately in
the two inward trajectories whenever the values at every step
end are nonzero and every distance step lies in \((0,3/4)\).
The caps contain no zero. With \(Y_0=q^{1/2}v\),
\[
 Y_0''+\left(\frac{35}2G-\frac52-\frac{35}{16}r^2\right)Y_0=0 .
\]
Successive zeros are separated by at least \(\pi/\sqrt{15}>3/4\)
by the Dirichlet inequality. Thus the count is exact. A definite
count of four is required on at least one cell of each graph, and
every successful count is checked. It propagates on connected
graphs since the zeros are simple and the signs at the axes are
strict.

## Interval proof

The [driver](four_patch.py) builds the [C++ verifier](four_patch.cpp).
Use the complex polynomial bounds of [the offset proof](tilt_offset.md)
and [the bidisk arithmetic](ends_vertex.hpp). Write
\[
 g=g_c+w\xi,\qquad k=k_c+u_0\eta,\qquad |\xi|,|\eta|\le1.
\]
The subscript \(c\) here denotes a cell center. On \(A,D\),
\(w,u_0\) are the full real widths. On \(B,C\) the radii are six
and four times the full widths. The real parameters then satisfy
\(|\xi|\le1/12,\ |\eta|\le1/8\) on those two regions. All inputs
are dyadic. In the verifier `System::k` denotes \(K\).

### Propagation and contraction

A double-precision Newton calculation proposes a vector \(X\)
of bidisk polynomials of total degree six and a numerical matrix
\(M\). No error claim from those iterations is used. Rebuild the
residual \(E(X)\) with analytic remainders, and enclose \(E'\)
throughout the complex tube of coordinate radii \(10^{-6}\) around
\(X\). For the latter computation propagate first derivatives in
at most six inputs on each step. Use the value norm plus
\(2^{-10}\) times the sum of the derivative norms. This first-jet
norm is submultiplicative.

Here are details of the time-series bound in `tail`. In normalized
step time compute through \(N=24\) by coefficient comparison.
For each component let \(c_{ji}\) bound its coefficient norm and
\(S_j=\sum_{i=0}^N c_{ji}\). For proposed tails \(e_j\) define
\[
 L_j=c_{jN}+e_j,\quad
 H_{jl}=\sum_{0\le i,m\le N,\ i+m\ge N} c_{ji}c_{lm}
       +e_j S_l+(S_j+e_j)e_l .
\]
Index from zero. With time norm bound \(d\), put \(b=d/(N+1)\).
For an interior step the right sides bounding the tails are
\[
 b(L_1,H_{21}/2+L_3,6L_0+H_{22}/2,H_{23}+H_{04},
             10L_3+3H_{24}/2,H_{25}/2,L_5).
\]
For a cap the components are
\((G,Q_xG_x,6G-2,Q_x^2G_{xx},Q_x^3W,Q_x,x)\).
The right sides are
\[
 T_0=bL_1+2dH_{20},\quad T_1=bL_3+2dH_{21},\quad T_2=6T_0,
 \quad T_3=2dH_{23}+bH_{04},
\]
\[
 T_4=2dH_{24}+10T_3/(N+4),\quad
 T_5=2dH_{25},\qquad T_6=2dH_{26}+bL_5 .
\]
The \(T_3\) substitution uses the just-computed coefficient in
the singular equation. Strict self-mapping is checked with a
factor .999. Induction bounds every partial tail and hence the
full series. The cap also checks \(2d(S_2+e_2)<.9\).
Bounds on a full step use its constant coefficient and the sum
of all higher norms, including the tail.

For each bidisk construct nonnegative bounds
\[
 C\ge|I-ME'|,\qquad d_*\ge |M|\,|E(X)|
\]
entrywise and verify \(d_*+C\rho<\rho\), with all
\(0<\rho_i<5\cdot10^{-8}\). The map \(x\mapsto x-ME(x)\)
contracts in the weighted maximum norm on the whole tube and
preserves the smaller box of radii \(\rho\). Invertibility
of both square matrices \(M,E'\) follows from the contraction.
The solution is holomorphic by uniform iteration, real on real
inputs and unique even among roots in the larger tube. Elimination
of the mesh variables and the nonsingular change of endpoint data
for \(K>0\) give the asserted local matching charts.

### Joining the graphs and identifying the saddle

At each real corner the verifier supplies 405 integers. In every
coordinate, both \(2^{24}X\) and the scaled true root are within
two of the integer. When adjoining two rectangles the driver checks
differences at most four in every coordinate at their common corners.
Thus at a checked corner the root from either lies within
\(8\cdot2^{-24}<10^{-6}\) of the other center polynomial. The
uniqueness theorem identifies the germs. Analytic continuation
identifies them all along the common edge. This works inductively
for subdivided rectangles and for joins on only part of an edge.
The \(A,B\) join uses \((5/32,1600/512)\), and the \(C,D\) join
uses \((1552/8192,12789/512)\).

The optional `--link` step checks the order-four box of radius
\(2^{-145}\) from [the Arb saddle proof](tilt_search.cert.py).
It encloses its \((g,k)\) in the selected tile and transports
both cap states to every internal mesh node with Arb, using the
exact binary time steps and splitting each ordinary step in two.
Shifting the join along an already matched orbit is valid since
the total distance is fixed and the two cut positions bracket
the join. This checks every scaled coordinate within four of
the verifier's corresponding integer at that parameter, hence
within the same uniqueness tube. The separate saddle replay
supplies existence and stationarity in the Arb box.

### Derivatives

At the join \(h=q_L/(q_L+q_R)\) and
\(\ell=(q_R x_L+q_L x_R)/(q_L+q_R)\).
[Factor \(K_{\rm aff}\)](four_analytic.md) into six positive
linear factors times a constant divided by \(\ell^6\). On the
real cell bound the derivatives of each factor, \(a,h,\ell\)
by polynomial differentiation and Cauchy's estimate for the
analytic remainder. For derivative \((i,j)\) the multiplier is
\(i!j!2^{i+j}\) on \(A,D\) and at most
\(i!j!(1.1)^i(1.15)^j\) on \(B,C\), before dividing by
\(w^i u_0^j\). Differentiate the logarithms with interval
arithmetic. The main tests use \(J_g,kJ_k,J_{gg},k^2J_{kk}\).
In the fold boxes the signs of \(J_{ggg},J_{gk}\) are unchanged
by suppressing their positive scale divisors. For a horizontal
edge evaluate \(J_g\) at its midpoint and inflate by half its
width times the whole-cell bound on \(|J_{gg}|\).

There is one removable singularity in the \(kJ_k\) calculation
for \(D\). At \(k=0\), \(D_L=g_R=0\), the A–C limit with
\(\ell=2h-a\). For clarity, the right cap has \(G=p_R x+O(x^2)\)
and \(P=D_R x/2+O(x^2)\) in unit inward gauge. The limiting
\(P\) cannot vanish in the interior. An isolated zero of order
\(m>0\) would give a nonzero term of degree \(2m-2\) in the
conserved scalar from \(PP''-(P')^2\). Hence the integrated
[logarithmic equation](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
for \(GP\) gives \(-2h=\int(-2+4G)\,dx=(-2\ell-2)/3\).
Thus \(f=\ell-2+3a\) vanishes at \(k=0\). On the first cell
the checker verifies \(f_k>0\) and bounds \(kf_k/f\) by the ratio
of two independent copies of the derivative enclosure, by the
mean value theorem. The driver uses only the \(kJ_k\) sign here.

### Arithmetic and replay

Use IEEE binary64 with round-to-nearest, gradual underflow, no fast
math and no contraction of floating-point operations. The bounds
follow [the scalar guards](tilt_offset.md). In the specialized
bidisk product the constant term takes one product. Each other
coefficient sums at most 16 products. Roundoff is bounded by
\(1.12\cdot10^{-16}\) times the absolute constant product plus
\(4\cdot10^{-15}\) times the sum of absolute nonconstant products.
For addition use \(1.12\cdot10^{-16}\) times the output coefficient
norm. The ordinary positive sums are padded by a factor
\(1+10^{-12}\) and an additive \(10^{-290}\). The longest matrix
sums have 405 terms. The time-tail check uses its separate .999
slack. Assertions are required.

From the problem directory with C++17, Python and python-flint 0.6.0
run the following commands for the algebraic checks and identification
of the saddle. The first also needs SymPy.

~~~sh
python3 -B research/detached/general/four_analytic.py
python3 -B research/detached/general/tilt_search.cert.py 4
python3 -B research/detached/general/four_patch.py --jobs 12 --link
~~~

The [recorded replay](four_patch_replay.txt) verified 5,636 cells in total, with 4,335
in \(A\), 768 in \(B\), 64 in \(C\) and 469 in \(D\). These include
the smaller boxes used for the two merger proofs.

The last command without `--link` needs no third-party Python
packages. It proves existence, attachment and the stated critical
point counts independently of the earlier saddle calculation.

