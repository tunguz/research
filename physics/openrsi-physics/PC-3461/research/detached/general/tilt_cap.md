# The first volume cut on faces B and C

[The cap routine](tilt_cap.hpp) takes the two algebra elements
\(m,t\) and a face index. Index 0 uses jets \((g,P_0,D_0)=(m,0,mt)\),
index 1 uses \((0,m,2mt)\). It returns \((R,p,L,H,Q)\) at volume
coordinate \(x_*=1/8\) in the [face equations](../../../TAIL_FACES.md#1-the-finite-domain).
The last entry is the actual \(Q\), so the log scale of \(q=\sqrt Q\)
at this cut is \(\frac12\log Q\).

The optional vertex input uses a radial scale that stays positive
at the vertex and evaluates \(L\) by its flux equation. Its jet
table and extra series bound are in the
[vertex extension](ends_passage.md#1-computing-the-small-variable-at-the-first-cut).

## Series and errors

Use the [axis recurrence and tail inequalities](../../../TAIL_FACES.md#4-reaching-the-first-cut-from-the-axis)
with \(r=m\), \(P=P_0/m\), \(D=D_0/m\). In \(z=x/x_*\), the arrays
\(g,q,w\) store coefficients of \(G/m,Q/x,G_{xxx}/(mG)\).
The auxiliary \(y\) is the current coefficient of \(G_{xx}/m\).
The recurrence consists of polynomials and division by positive
integers, so it works unchanged in a commutative Banach algebra
with submultiplicative norm. The same tail inequalities apply by
the triangle and product bounds for this norm. This includes
complex parameters and Taylor jets when their full coefficient
norm is used.

At trial degrees \(N=36,48,56,64\), the loop through \(j=0,\ldots,N+2\)
accumulates \(W=\sum_{k=\max(0,N-j)}^N\|w_k\|\). The products
with \(g_j\) and the weighted \(q_{j+1}\) therefore supply all
the high-degree terms \(R_1,R_2\) from the cited inequalities.
The routine checks the supersolution bounds for the unknown
coefficient sums directly. The initial guess for \(e_w\) and the
early stopping tolerance affect only efficiency. Induction on
partial tails gives absolute convergence through \(z=1\), with
errors at most \(e_g,(N+3)e_g,e_q,(N+5)e_q\) respectively for
\(G/m,xG_x/m,Q/x,Q_x\). The last conversion uses
\(Q(\log GP)_x=2(Q_x-x-c)/3\), with \(c=-1/2,-2\)
respectively, and the algebraic expression for \(L\) in the
face equations.

The caller supplies validated arithmetic, including division,
square root, norm upper bounds and inflation by a norm ball.
The scalar bounds use nonnegative sums and products in binary64,
with strict arithmetic and \(\mathrm{tup}(v)=v(1+10^{-12})+10^{-290}\)
on finite nonnegative inputs below \(10^{100}\). Each outward
step in a verified inequality covers fewer than 20 operations.
Their relative roundoff is below \(10^{-14}\) in the normal range.
The two high-degree sums already have an additive guard after each
term. In the tail tests any product later multiplied by a potentially
large factor is added first to a sum at least \(10^{-290}\), or
contains the guarded factor \(x_*\|m\|\) first and is followed
only by division by an integer. Thus a subnormal absolute error
below \(10^{-322}\) is also covered. The division by \(1-\bar Q\)
is used only to initialize a trial bound.

## Real cap positivity up to the cut

For real input take \(0<D_0\le60\), and either B with
\(0<m\le5/4\) or C with \(0<m\le6\). These suffice for the
admissible caps by the face bounds. Then \(G,Q,P>0\) throughout
\(0<x\le1/8\).

Indeed bootstrap \(0<G<2\) and \(0<Y\le1\) for
\(Y=G_{xx}/G_{xx}(0)\). When the denominator vanishes \(G\) is
affine and the same estimates hold with its quadratic term zero.
From \(Q_{xx}=6G-2\), the quotient \(Q/(x(1-x))\) is nondecreasing,
so \(Q\ge x(1-x)\). Integrating the scalar mode equation as in
[the initial jet estimate](../../../TAIL_FACES.md#1-the-finite-domain)
gives
\[
 0< -G_{xxx}/(G G_{xx}(0))\le10/3+10x,\qquad
 Y\ge1-2(10x/3+5x^2)>0.
\]
In case B the initial second derivative is
\(D_0+2m(1-m)\in[-m/2,60.5]\). Thus
\(m(1-2x-x^2/4)\le G\le5/4+5x/8+60.5x^2/2<2\).
In case C it is \(D_0-2m\), giving
\(m(x-x^2)\le G\le6x+30x^2<2\).
These strict bounds close the bootstrap. Near the axis
\(P_x(0)=2D_0\) on B and \(P/G\to t\) on C. The linear
first-order equation for \(GP\) from the flux above preserves
its positivity to the cut. These real estimates are independent
of the parameter enclosures for the complex series.
