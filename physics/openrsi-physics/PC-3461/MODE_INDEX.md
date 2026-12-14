# A test for compact components using the actual oscillation mode

The [support theorem](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes)
forces every compact detached component to contain a solution with a
nonzero regular first variation at fixed \(K\) and fixed inward slopes.
We give an **equivalent** test for that variation, with a scalar
constraint involving \(W=G'''/G\) itself. This gives two consequences.

* At each homogeneous resonance, including order zero, a computable
  neighborhood excludes such points on non-affine profiles of **either**
  sign. There is no need to know a lower bound on the amplitude of \(W\).
* At arbitrary profiles a sequence of finite matrix tests with explicit
  tail estimates detects every case of trivial kernel in the limit.
  This is a pointwise result. It gives no uniform bound on the matrix
  size over a noncompact family.

These results do not rule out such points throughout the interior.
The proofs are analytic, outside Lean. See [exact checks and example
radii](verify_mode_index.py). All intervals below have length one and
\(\Lambda=-1,c=1\).

## 1. The exact linear problem

Put \(R=Q'\), \(F=Q(\log G)'\), \(H=Q(\log GP)'\),
\(L=P/G,\ J=K/(GP^2)\). Throughout, \(Q\) is positive between
simple zeros, and \(G,P\) are smooth and strictly positive including
at the two axes. Use smooth real triples \((\alpha,y,z)\) without
any prescribed endpoint values. Set
\[
\begin{split}
 \mathcal A={}&\int_0^1 Q^2P\bigg[
 Q(\alpha'-Jy)^2+(4-20G)\alpha^2
 + QJ\{Qy'^2+(4-20G)y^2\}\\
 &\hspace{40mm}+4z\alpha
 -\frac1L\{Qz'^2+(10-20G-L)z^2\}\bigg]\,dx ,\\
 \ell(y)={}&\int_0^1 Q^3 W y\,dx .
\end{split}                                                    \tag{1}
\]
**Theorem.** The radical of the polarized form \(\mathcal A\)
is isomorphic to the space of regular linearized fields at fixed
interval and fixed slopes, allowing \(K\) to vary. On this space
\[
                       \delta\log K=-3\ell(y).                   \tag{2}
\]
In particular test all three equations against **all** triples
before imposing \(\ell=0\). Testing only against triples satisfying
the constraint could give spurious fields.

### Reversibility of the primitive system

Use the notation and equations (4)–(6) of the
[slope calculation](SLOPE_INDEX.md#1-a-symmetric-system-from-the-cumulative-densities),
writing \(u=\delta Q\) at fixed \(x\). They also hold if \(K\)
varies. Indeed the four total integrals used there are stationary by
the flux equations alone. We first check the converse.

Given a solution of (4) vanishing quadratically at each end,
write \(p_{-1}=p_3=0,\ p_0=4u,\ p_1=A,\ p_2=-B\) and
\(w_i=p_i-p_{i+1}\) for \(-1\le i\le2\). Take
\(dx/dt=Q,\ C=(-4Q,6QG,QL,QJ)\) and dots in \(t\).
Integrate \(\dot z_i=w_i/C_i\) and choose constants so that
\(z_{i-1}-z_i=\dot p_i/(C_{i-1}C_i)\) at one point. Equation
(4) preserves these equalities. Each \(z_i\) is smooth in \(x\)
since \(w_i/(Q C_i)\) is smooth up to both caps. Set
\[
 \delta x=Qz_{-1},\qquad
 D_i=\delta\log|C_i|=\dot z_i+(\log|C_i|)^{\displaystyle\cdot}z_i
\]
at fixed \(t\). Then \(\delta\dot x=Q D_{-1}\) and
\(\dot D=M(C_i z_i)_i\), by taking the differences of the
\(\dot p_i\) equations, with \(M\) the matrix of the slope
calculation. Thus \(\ddot D=M(C_iD_i)_i\). The null vector
\((-6,3,2,1)\) of \(M\) makes
\(-6D_{-1}+3D_0+2D_1+D_2=\delta\log K\) constant.

Returning to fixed \(x\) subtracts
\((\log|C_i|)^{\displaystyle\cdot}z_{-1}\) from each \(D_i\).
This gives \(\delta Q=u\), fixes both slopes and gives smooth
variations of \(G,L,J\). Taking the rows for \(\log Q,\log G\)
and \(\log(GP)\) recovers the equations for \(R',F',H'\).
The linearized energy follows as well. The derivative of
\(R(F+H)-F^2+FH-H^2-Q(6G+L+J-4)\) is zero by those equations,
and the quantity vanishes at an axis. The only freedom in the
primitives is a common additive constant, which cancels at fixed
\(x\). Integrating \(\delta C_i=(C_i z_i)^{\displaystyle\cdot}\)
from the left recovers the primitives, proving the inverse assertion.

### A change of variables and one auxiliary function

Equations (5) and (6) of the slope calculation are exactly
stationarity of
\[
 \tfrac16\big(h[A,B]+8\langle u,A\rangle-4\langle u,Tu\rangle\big).
\]
There are no additional boundary terms for quadratically vanishing
unknowns and tests. Substitute
\[
 A=6Q^2P\alpha,\qquad B=KQ^2\beta/(G^2P),\qquad u=3Q^2Gz .
\]
After integration by parts the form becomes
\[
 \int Q^2P\left[
 Q\alpha'^2+(4-20G)\alpha^2+\frac{QJ}{6G}\beta'^2
 -J(\alpha+\beta)^2+4z\alpha
 -\frac1L\{Qz'^2+(10-20G-L)z^2\}\right] dx .                    \tag{3}
\]
For example the three logarithmic derivatives multiplied by \(Q\)
of the factors of \(\alpha,\beta,z\) are \(2R+H-F,2R-H-F,2R+F\).
Use \(R'=6G-2,\ F'=2G-2+L,\ H'=4G-2+J\).

Replace \(-Q^2PJ(\alpha+\beta)^2\) in the integrand by
\[
        \frac{\chi'^2}{Q^2PJ}+2\chi'(\alpha+\beta),
        \qquad \chi=Q^3PJ y .
\]
At a stationary point of (3), the \(\beta\) equation gives
\[
        y=\beta'/(6G),\qquad
        \chi'=-Q^2PJ(\alpha+\beta).                               \tag{4}
\]
Conversely, integrate the terms linear in \(\chi'\) by parts and
complete the square in \(\beta'\), leaving \(\beta'=6Gy\).
This elimination is exact since any smooth derivative is possible.
In \(\chi'^2/(Q^2PJ)\) use
\(\chi'=Q^2PJ[Qy'+(3R-H)y]\). The resulting potential from this
square is \(-(3R-H)'=4-14G+J\) in units of \(Q^3PJ\).
Subtract \(6G\) from eliminating \(\beta'\), and absorb \(J\)
into the square in (1). This proves the formula for \(\mathcal A\).
Given any stationary triple of (1), recover
\(\beta=-\alpha-Qy'-(3R-H)y\). Indeed the \(y\) equation says
\((Qy'+(3R-H)y+\alpha)'=-6Gy\). Thus both relations (4) hold
with the correct constant of integration. No kernel is lost or added.

### The scalar constraint

In \(v=\int_0^x L\), put \(f=6G/L,\ q=J/L,\ Z=qA+fB\).
The primitives satisfy \(A_{vv}=\delta f,\ B_{vv}=\delta q\).
Differentiating \(dx/dv=(f^3q/(216K))^{1/6}\) at fixed total
length, and integrating twice as in
[the second moment calculation](INTERIOR_SUPPORT.md#a-strictly-monotone-weight-at-order-zero),
gives
\[
  \tfrac16\delta\log K=\int S Z\,dv,\qquad S'=-GP W/(12K).
\]
But \(Z\,dv=6Q^2PJ(\alpha+\beta)\,dx=-6\chi'\,dx\).
The boundary term vanishes, so \(6\int S'\chi\,dx=-\ell(y)/2\).
This proves (2). At affine solutions the functional vanishes
identically. At nearby non-affine solutions its **direction** matters
even when its norm is arbitrarily small.

## 2. Explicit neighborhoods at every order

Fix \(n\ge0\). Use the constants
\[
 d=x(1-x),\quad b=\frac{10}{3(n+3)(n+4)-8},\quad m=(1-b)/3,
 \qquad L_0=2-2m,\quad P_0=mL_0,\quad J_0=2-4m .
\]
Thus \(3/14\le m<1/3\). The homogeneous reference profile has
\(Q=bd,\ G=m,\ P=P_0,\ J=J_0\). Consider a **non-affine**
profile and use continuous endpoint limits in
\[
 r=Q/(bd),\qquad p=P/P_0,\qquad s=J/J_0 .
\]
Require all five quantities
\[
     |G-m|,\quad |r-1|,\quad |p-1|,\quad |s-1|,\quad |L_0/L-1|
                       \quad\le\epsilon .                         \tag{5}
\]
We give a finite sufficient condition on \(\epsilon\). Only the
reference order is needed in this condition.

### Reference blocks

Use \(\gamma=\sqrt{bJ_0}\,y\) and divide the form by \(b^2P_0\).
Expand \(\alpha,z\) in polynomials \(p_j\) orthonormal for \(d^2 dx\)
in increasing degree, \(j\ge0\). Use
\(q_j=p_j'/\sqrt{j(j+5)}\), \(j\ge1\), for \(\gamma\), orthonormal
for \(d^3 dx\). Indeed
\(-d^{-k}(d^{k+1}u')'\) is symmetric on polynomials for the
weight \(d^k\), preserves each degree filtration, and has leading
eigenvalue \(i(i+2k+1)\) in degree \(i\). This proves the assertions
by integration by parts and orthogonality. Polynomials are dense
also in the derivative norms below, by uniform approximation of
the derivative and one integration on smooth functions.

Put \(t_j=bj(j+5),\ j_*=n+1,\ t_*=t_{j_*}=10m\).
Use the norm with squared weights \(1+t_j\) on each coefficient,
i.e. \(\|v\|_b^2=\sum_j(1+t_j)|v_j|^2\). For each of \(\alpha,z\)
this is the integral of \(d^2(u^2+bd u'^2)\), and for \(\gamma\)
it is the integral of \(d^3((1+6b)u^2+bd u'^2)\).
In the order \(\alpha,\gamma,z\) the reference form is the sum
of blocks
\[
 M(t)=\begin{pmatrix}
  t+4-20m&-\sqrt{J_0t}&2\\
  -\sqrt{J_0t}&t-6m&0\\
  2&0&-(t+10-20m-L_0)/L_0
 \end{pmatrix},\qquad t=t_j .
\]
At \(j=0\) omit the middle row and column. Write \(C(t)\)
for the two by two matrix with those omissions. Directly,
\[
 \det M(t)=-\frac{(4b+t)(6b+t)(10b+3t-10)}{2(b+2)},\quad
 \det C(t)=-\frac{120b^2+38bt+3t^2-2t}{2(b+2)} .
\]
Thus there is exactly one singular full block, at \(j_*\).
Both \(C(0)\) and \(C(t_*)\) are invertible. This explains why
an estimate ignoring (2) would lose a direction even in the limit.

Let \(B_j=C(t_j)\) for \(j=0,j_*\), and \(M(t_j)\) otherwise.
The following constants involve only finite calculations:
\[
\begin{split}
 R_n&=\max\{3,\ \max_{t_j<16}(1+t_j)\|B_j^{-1}\|_{\rm F}\},\\
 D_n^2&=(1+t_*)\big(1+J_0t_*|C(t_*)^{-1}(1,0)^{\mathsf T}|^2\big),\\
 g_n&=\min_{j\ge1,\ j\ne j_*}\frac{|t_j-t_*|}{1+t_j}.
\end{split}
\]
Here F denotes Frobenius norm. For \(g_n\) use only the adjacent
available indices. For \(t\ge16\) each absolute diagonal minus its
off-diagonal row sum is at least \((1+t)/3\). For example the first
row gives at least \(t-14/3-(6/5)\sqrt t\), the second at least
\(t-2-(6/5)\sqrt t\), and the third at least \(7t/11-2\).
Apply the largest-coordinate estimate to each eigenvector. Thus
\(R_n\) bounds the inverse from the dual norm to the indicated norm
on the subspace omitting \(\gamma_{j_*}\).

### The test and its proof

Define
\[
 e=(1+\epsilon)^6-1,\quad E=7e+22\epsilon(1+e),\quad
 E_W=\tfrac{10}3 e+28\epsilon(1+e),\qquad \rho=E_W/g_n .
\]
**Exclusion.** At any non-affine solution satisfying (5), there is
no nonzero field preserving both slopes and \(K\) if
\[
 \boxed{\quad \rho<1,\qquad
 R_n E+D_n\left(e+(1+e)\frac{\sqrt{1+t_*}\rho}{\sqrt{1-\rho^2}}\right)<1 .\quad}       \tag{6}
\]
Each order admits a strictly positive radius. This excludes compact
components lying entirely in the indicated neighborhoods, even if
the shooting equation has singular points there.

For example, the [rational checker](verify_mode_index.py) gives
these sufficient radii for the five simultaneous bounds in (5).
They are conservative and shrink rapidly with order.

| \(n\) | 0 | 1 | 2 | 3 | 4 | 10 | 50 | 100 | 1000 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(-\log_2\epsilon\) | 10 | 10 | 11 | 12 | 12 | 15 | 23 | 27 | 40 |

Run `python3 -B verify_mode_index.py` with SymPy. Optional integer
arguments select any finite list of orders. The computation squares the
Frobenius norms before taking rational upper bounds on the square roots.
It checks the reference identities and (6). It does not run the
variable-profile test of §3 over a family of solutions.

For clarity we bound each perturbation. The coefficients of the
three kinetic terms relative to their reference values are
\(r^3p,r^4ps,r^3p L_0/L\), respectively. The three potentials
in the weights \(d^2,d^3,d^2\), **including** the square in (1),
are
\[
  (4-20G)r^2p,\qquad (4-20G+J)r^3ps,\qquad
                   -(10-20G-L)r^2p/L .
\]
The derivative coupling has relative factor \(r^3ps\) and the
\(\alpha,z\) coupling has relative factor \(r^2p\).
Every product of at most six of the ratio factors differs from
one by at most \(e\). Thus the diagonal errors in the form norm
are bounded by
\[
 \tfrac83e+20\epsilon(1+e),\quad
 2e+22\epsilon(1+e),\quad
 (1+40/11)e+15\epsilon(1+e).
\]
Here \(|4-20m+J_0|\le2,\ J_0\le8/7\).
Use Cauchy–Schwarz on each kinetic and mass pair together.
The off-diagonal errors are at most \((6/5)e,2e\) since the
derivative coupling pairs \(\sqrt b\alpha'\) with \(\gamma\)
in the same weight \(d^3\). The maximum row sum is bounded by \(E\).

The actual \(W\ne0\) satisfies
\((Q^4W')'+(28G-6)Q^3W=0\). Test against the \(q_j\) basis
and divide by \(b^3\). Its reference form has entries
\(t_j-6b+6-28m=t_j-t_*\). The coefficient changes are bounded
in the \(\gamma\) form norm by \(E_W\), using \(r^4,r^3\) and
\(|6-28m|\le10/3\). Write \(W=w q_{j_*}+W_\perp\).
Inverting on the complement gives
\[
 \|W_\perp\|_b\le\rho\|W\|_b,\qquad
 |w|\ge\sqrt{(1-\rho^2)/(1+t_*)}\,\|W\|_b .
\]
Since \(\int d^3 r^3 W\gamma=0\), splitting off the term
\(w\gamma_{j_*}\) gives
\[
 |\gamma_{j_*}|\le
 \left(e+(1+e)\frac{\sqrt{1+t_*}\rho}{\sqrt{1-\rho^2}}\right)
                         \|v\|_b,\qquad v=(\alpha,\gamma,z).
\]
Finally project the stationarity equation to the space omitting
\(\gamma_{j_*}\). The inverse applied to the perturbation costs
at most \(R_n E\|v\|_b\). The remaining contribution, including
the omitted coefficient itself, has norm \(D_n|\gamma_{j_*}|\)
by solving the two remaining equations in that block. Their sum
is strictly less than \(\|v\|_b\) for any nonzero \(v\) under (6),
a contradiction.

## 3. A convergent test away from the reference profiles

Here \(Q,G,P,J\) need not be close to constants or symmetric.
For a non-affine profile use \(W\) itself or \(W/W(0)\) in the
constraint. The second choice extends to the compactified
fixed-order strip using the normalized regular mode, by
[compactness](COMPACTNESS.md). At such an affine limit this tests
the limiting constraint on approaching non-affine solutions, **not**
the unconstrained affine field. The
[affine lift](INTERIOR_AFFINE.md) shows the limiting test is injective
at every resonance.

### Matrices assembled from the profile

Let \(a=Q/d\), \(k=(2,3,2),\ \sigma=(1,1,-1)\). Define
\[
 h=(a^3P,\ a^4PJ,\ a^3P/L),\qquad
 V=(a^2P(4-20G),\ a^3PJ(4-20G+J),\ -a^2P(10-20G-L)/L).
\]
Write \((\alpha,y,z)_i=s_i u_i\) with \(s_i=h_i^{-1/2}\).
Use the Hilbert space completion of smooth triples for
\[
       \|u\|^2=\sum_i\int d^{k_i}(u_i^2+d u_i'^2)\,dx .
\]
The leading operator in this norm is the isometry
\(D=\operatorname{diag}(\sigma)\). Denote by \(A\) the bounded
self-adjoint operator representing (1) in these variables. Its
remainder \(A-D\) has quadratic form
\[
 \sum_i\int d^{k_i}U_i u_i^2
 +2\int d^2 B u_1u_3
 +2\int d^3(Cu_1'u_2+E u_1u_2),
\]
where
\[
\begin{split}
 U_i&=s_i^2 V_i-\sigma_i+
 \sigma_i\left[d h_i(s_i')^2-
 d^{-k_i}(d^{k_i+1}h_i s_i s_i')'\right],\\
 B&=2a^2P s_1s_3,\qquad
 C=-a^3PJ s_1s_2,\qquad E=-a^3PJ s_1's_2 .
\end{split}
\]
These are smooth coefficients. The last row of the test is
\(\ell=\int d^3 Z u_2\), with \(Z=a^3 W s_2\) using the chosen
normalization. All integrals are in \(x\).

Use polynomials of degrees \(0,\ldots,N\) separately for each
component, orthonormal in its indicated Hilbert norm. Denote the
orthogonal projection by \(\Pi\). Assemble the finite matrix with
the rows of \(\Pi A\Pi\) and the single extra row \(\ell\Pi\)
on the finite subspace. Call its least singular value \(\mu_N\).
Set \(T_N=[1+(N+1)(N+6)]^{-1/2}\), and with unmarked coefficient
norms denoting sup norms put
\[
 \begin{split}
 H={}&\sum_i\|U_i\|+2\|B\|+2\|E\|\\
     &+2\|C\|+\sqrt7(3\|C\|+\|C'\|/4),\\
 \tau_N={}&T_N(2H+\|Z\|_{L^2(d^3 dx)}).
 \end{split}
\]
**Stopping condition**
\[
                         \min(1,\mu_N)>\tau_N .                   \tag{7}
\]
Success excludes a nonzero field. Conversely if there is no nonzero
field, (7) succeeds for all sufficiently large \(N\). For a rigorous
computer test one needs upper enclosures on the coefficient norms
and integral errors and a lower bound on the matrix singular value.
For instance \(\mu_N>\tau_N\) is equivalent to positive definiteness
of the finite Gram matrix minus \(\tau_N^2 I\). No floating-point
rank decision is needed.

### Tail estimate

A unit triple supported on degrees above \(N\) has each mass norm
at most \(T_N\), by the same polynomial calculation as in §2.
This directly bounds all the terms paired with a second unit
triple except the derivative coupling when \(u_1\) is high. In
this case integrate the derivative onto \(d^3 C v_2\). The norm
of \(d^{-2}(d^3 C v_2)'\) in \(L^2(d^2 dx)\) is at most
\[
           \sqrt7(3\|C\|+\|C'\|/4)+\|C\|.
\]
Indeed for any smooth \(w\), integrating \((d^3d'w^2)'\) and using
\(d'^2=1-4d\) gives
\[
  3\int d^2 w^2=14\int d^3 w^2-2\int d^3 d'ww',
  \qquad
  \int d^2 w^2\le 7\int d^3w^2+\tfrac12\int d^4w'^2 .
\]
The estimates extend by density. Consequently
\(\|(A-D)(1-\Pi)\|\le H T_N\). Self-adjointness controls the
other side too. The operator \(u\mapsto(Au,\ell u)\) differs by
at most \(\tau_N\) in operator norm from the finite test extended
by \(D\) on the orthogonal complement. The latter has lower bound
\(\min(1,\mu_N)\). This proves sufficiency, and shows \(A-D\)
is compact.

### Why the converse uses the same regularity

A weak kernel vector is smooth in the interior by integrating the
three equations in one dimension. It is also smooth at each end.
For example at \(x=0\), Cauchy–Schwarz with the derivative weights
gives \(u_1,u_3=O(x^{-1})\) and \(u_2=O(x^{-3/2})\). The flux
equations for \(u_1,u_3\) have the form
\[
 (d^3(\sigma_i u_i'+c_i u_2))'=d^2\sum_j b_{ij}u_j ,
 \quad i=1,3,\qquad
 (d^4 u_2')'=d^3(b_{22}u_2+b_{21}u_1+C u_1')
\]
with smooth coefficients, \(c_1=C,\ c_3=0\). The first two
integration constants must be zero by finite energy. Integrating
therefore gives \(u_1',u_3'=O(x^{-3/2})\). The last flux has zero
integration constant for the same reason and yields the same
bound on \(u_2'\). All components are now \(O(x^{-1/2})\).
Repeating first gives derivatives \(O(x^{-1/2})\), hence continuous
endpoint values, then continuous derivatives. Indeed dividing
an integral from zero of \(d^k f\) by \(d^{k+1}\) preserves
\(C^r\) regularity by the substitution \(s=tx\).
This bootstraps first the derivatives of \(u_1,u_3\), then that
of \(u_2\), to every order. The right endpoint is identical in
inward distance.

Thus if the regular kernel with the scalar constraint is trivial,
the extended operator is bounded below. Otherwise a sequence of
unit vectors with output tending to zero would, by compactness
of \(A-D\) and invertibility of \(D\), have a convergent subsequence
to a unit kernel vector. Since \(\tau_N\to0\), the finite lower
bounds then stay uniformly positive for all sufficiently large \(N\),
proving necessity of eventual success.

On a compact family with the normalized mode and no kernel one
cutoff works uniformly, by continuity in operator norm and uniform
coefficient bounds. In particular the problem on an angular strip
has an exact finite-test formulation **conditional on absence of
the fields**. This does not imply that verification terminates on
a family containing even one such field. A field is a necessary
condition at some point of a compact component, not sufficient
evidence for one.
