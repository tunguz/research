# Axis transfer with a fourth order remainder at the double end

Use the notation of [the enlarged transfer](D_ENLARGED.md),
including \(R,p,u,l\), the vector \(\alpha\), and \(A=|\alpha|\).
Fix \(447/1024\le m\le449/1024\), \(K=8m^3(1-m)^2(1-2m)\).
In the unit inward volume coordinate \(x\) write \(g=G(0)\),
\(v=G_x(0)\), \(\lambda=G_{xx}(0)\), \(d=g-(1-2m)\).

**Axis-to-cut theorem.** Every nonconstant regular stable shot in
\[
                 |d|\le .00005,\qquad |\lambda|\le .0002             \tag{1}
\]
reaches a cut with
\[
 \begin{gathered}
  -1.1\le R\le-.8,\quad |u|\le.25,\quad |l|\le.125,\quad
   .10\le p\le.18,\quad A\sqrt p\le.0045,\\
  \delta R\ne0,\qquad |\delta p|\le3p|\delta R|,\qquad
  |\delta\alpha|\le12A|\delta R|.
 \end{gathered}                                                       \tag{2}
\]
The variation is at fixed \(m,c\). The result uses
[an interval computation](d_next_axis.cpp) outside Lean.
The passage from (2) to a nonzero stable derivative is a separate
[finite-cut argument](D_NEXT.md). Combined with that argument,
[the wedge estimate](MODE_WEDGE.md) gives one simple shot throughout
the full axis plane at each signed \(0<|c|\le 1/26250\).

## Initial data

Use [the input coordinates and fixed-direction derivative](D_TRANSFER.md#input-coordinates-and-the-fixed-c-derivative),
\(a=3m-1,\ P_0=v+2g(1-g),\ \mu=(v-a^2+3ad)/a^2\). In particular,
\[
 F=2gP_0[\lambda+2(1-g)(P_0-g)]=K,\qquad N=F_g-3aF_v .
\]
The checker verifies \(N,F_v>0,\ .098<g<.162,\ .296<P_0<.342\),
\(a^2 F_v/N\le.15,\ 2gP_0/(a^2F_v)<10\) and \(|\mu|\le.002\).
The straight segment from the origin in \((d,\lambda)\)
stays in this box. The earlier normalization \(\delta\mu=1\)
works as follows. Take the \(h_i\) radius at fixed volume to be
\(.001\). The bounds \(.09<g<.17,\ .29<P_0<.35\), and
\(0<K/(2gP_0)<.5\) there still give
\(1<\lambda_h<2.3,\ |\lambda_{Uh}|\le.6,\ |\lambda_{hh}|\le5\)
from the same formulas. Thus
\[
 \mu_c\le-\frac{.098}{5\cdot.15}
       +10(.6+5/4+2.3)\cdot.000201<-.12 .
\]
Here the subscript denotes the derivative in axis log volume
at fixed \(c\). Consequently \(|\delta\lambda|\le60|\lambda|\).
The code checks \(|\delta g|\le.15\) using
\(\delta g=-(a^2F_v+2gP_0\delta\lambda)/N\).

Use \(w=ax,\ z=1-w,\ D=aQ,\ Y=G_{xx}/\lambda,\
 W=G_{xxx}/(G\lambda)\), and \(H_j\) for the \(j\)-fold integral
of \(Y\) from zero. Equation (5) in
[the first axis transfer](D_TRANSFER.md#recenter-on-the-exact-double-end)
gives the recentered formulas for \(G,G_x,D,D_w\) and
\[
           Y_w=GW/a,\qquad DW_w=-10Y-3D_wW .
\]
There is no nonconstant regular stable shot with \(\lambda=0\).
The normalized scalar equations extend over zero mode for
the interval calculation.

The [earlier bootstrap](D_ENLARGED.md#6-from-the-axis-to-the-earlier-cut)
through \(w_0=1/1024\) uses
\[
 .997\le Y\le1,\quad -3.37\le W\le-3.28,\quad
 |\delta Y|\le.003,\quad|\delta W|\le.06 .
\]
Indeed \(0\le H_j\le w^j/j!,\ |\delta H_j|\le.003w^j/j!\)
on this bootstrap, so the recentered equations give
\[
 .122<G<.129,\quad |\delta G|<.16,\quad
 .998w\le D\le1.001w,\quad |\delta D|\le.002D.
\]
The identity \(-W=10D^{-3}\int_0^w D^2Y\) improves the bounds on
\(W\) and gives \(|\delta W|\le 3.37(.003+5\cdot.002)<.06\).
Integrating \(Y_w=GW/a\) and its derivative closes the bounds.
Moreover \(1.26<-Y_w<1.44\). Hence at the starting cut the
checker can take
\[
  Y\in[.99858,.99878],\qquad
  H_j\in\frac{w_0^j}{j!}\left(1-[1.26,1.44]\frac{w_0}{j+1}\right).
\]
This extra precision keeps the interval for the fourth integral
narrow enough to control \(D\) near its minimum.

For each angular bin choose a fixed floating number \(\beta\)
close to \(4.18-95(m_{\rm mid}-7/16)\).
This approximates the [linear center](MODE_WEDGE.md#the-center-of-the-linearized-problem).
Its accuracy is immaterial to the proof. Put \(\nu=\mu+\beta\lambda\).
By the mean value theorem along the segment from the origin,
\[
 \nu=\frac{-Nd+(\beta a^2F_v-2gP_0)\lambda}{a^2F_v},\qquad
 d=\frac{-a^2 F_v\nu+(\beta a^2F_v-2gP_0)\lambda}{N},
\]
where both coefficients use a common intermediate point.
These formulas enclose the values. The derivative still uses
the original jet and \(\delta\nu=1+\beta\delta\lambda\).
In \(D\), group the last terms as
\(\nu w^3+\lambda(6H_4/a^3-\beta w^3)\), differentiating this
expression also for \(D_w\).

## A Taylor enclosure for the transfer

The code uses pairs of intervals for values and first variations.
Let \(s\) be the step length in \(w\). Propose a tube for the
four integrals and their variations over the step. From these
enclose \(G,G_x,D,D_w\) on the whole step with \(G,D>0\).
Choose \(e>0\) fixed and use \(X=(Y,eW)^t\). Write
\[
 M=s\begin{pmatrix}0&G/(ae)\\-10e/D&-3D_w/D\end{pmatrix},
 \qquad L\ge\|M\|_\infty,\quad L_1\ge\|\delta M\|_\infty
\]
using absolute row sums. Require \(L<.38\).
If \(n,n_1\) bound the initial norms of \(X,\delta X\),
then the integral equation gives bounds
\(y=n/(1-L),\ y_1=(n_1+L_1 y)/(1-L)\) on the step.
Integrating the first row and then the four integrals must give
strict containment in the proposed tube for both values and
variations. As in [the previous interval transfer](D_TRANSFER.md#interval-propagation-and-replay),
this verifies the tube by continuation.

Along the actual orbit define the transfer \(T\) by
\(s T_w=M T,\ T(w_{\rm start})=I\). The same integral norm
argument encloses
\[
 \|T-I\|_\infty\le L/(1-L),\qquad
 \|\delta T\|_\infty\le L_1/(1-L)^2 .
\]
For a quantity \(F\) write \(F_j=s^j\partial_w^jF/j!\) at the
point of expansion. Denote the rows of \(T_j\) by \(U_j,V_j\)
and let \(R_j\) here denote coefficients of \(D_w\). The recurrences
are
\[
\begin{aligned}
 U_{n+1}
   &=\frac{s}{ae(n+1)}\sum_{j=0}^n G_j V_{n-j},\\
 V_{n+1}
   &=-\frac{s}{(n+1)D_0}
       \left(10eU_n+\sum_{j=0}^n
         \left(3+\frac{n-j}{j+1}\right)R_j V_{n-j}\right),\\
 G_1&=sG_x/a,\qquad
 G_{n+2}=\frac{s^2\lambda Y_n}{a^2(n+1)(n+2)},\qquad
 Y_n=U_n X(w_{\rm start}),\\
 R_{n+1}&=\frac{s(6G_n-2{\bf1}_{n=0})}{a(n+1)} .
\end{aligned}
\]
Here \(D_0\) denotes \(D\) at the expansion point. For the second row,
multiply the differential equation by \(D\) before comparing
coefficients and use \(D_{j+1}=sR_j/(j+1)\).
The equations for \(G,R_j\) follow from \(G_{xx}=\lambda Y\)
and \(Q_{xx}=6G-2\).

Compute coefficients up to order three at the initial point with
\(T_0=I\). Compute fourth order coefficients over the full step
starting with the tube bounds and the displayed bounds on \(T,\delta T\).
Then the interval sum \(T_0+\cdots+T_4\) encloses the endpoint
transfer by Taylor's theorem. The same argument applies to its
variation, expanding that variation separately. For \(1\le j\le4\)
the updated integral enclosure is
\[
 \sum_{i=0}^{j-1} H_{j-i}(w_{\rm start})\,s^i/i!
           +s^j\sum_{i=0}^4\frac{i!}{(i+j)!}\,Y_i .
\]
The integral remainder uses the fourth order bound on the full
step since the integration kernel is nonnegative. This also applies
to the variation. Undo the scale \(e\) and update the floating
basis by the interval inverse as in the earlier transfer.

## Stopping tests and replay

The conversion to \(u,l,R,p,\alpha\) is the one in
[the previous transfer](D_TRANSFER.md#interval-propagation-and-replay).
For the vector bound, enclose \(\alpha/\lambda\) via its coefficient
matrix on \((Y,W)\) and include the contribution of
\(\delta\lambda/\lambda\in[-60,60]\) in \(\delta\alpha/\lambda\).
The product test uses \(A^2p<.000020249<.0045^2\).
The cut is allowed to vary across boxes. A change between
fixed \(w\) and fixed time in the variation adds a tangent
vector to the stable manifold and preserves the transversality test.
The other accepted outcomes are violations of the volume,
slope or radial inequalities in
[the earlier axis proof](D_ENLARGED.md#6-from-the-axis-to-the-earlier-cut).
A failed step or missing decision by \(w=1+1/128\) leads to refinement.

The checker takes 16 equal angular bins, verifies
\(|\nu|\le2^{-10}\), then uses bisection with common endpoints
in \((\nu,\lambda)\). It discards intervals disjoint from the
initial enclosure of \(\nu\). Both initial axis widths have
outward slack. The grid in \(w\) uses exact dyadic steps.
The binary64 arithmetic assumptions and interval padding are
as in [the wedge proof](MODE_WEDGE.md#replay).
Weights, basis choices and the bin-dependent \(\beta\) are
regarded as exact floating constants after selection.

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math d_next_axis.cpp -o /tmp/pc3461-d-next-axis
/tmp/pc3461-d-next-axis
~~~

In 32,594 attempts the replay verified 12,325 transfers,
2,034 volume or slope exclusions and 2,562 radial exclusions.
The other attempts led to subdivision.
