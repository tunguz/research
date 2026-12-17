# An explicit tail estimate for the normal curvature

Work in the [first-variation integral](contact_integral.md), including
its time \(t\), its normalization at infinity and its sign convention.
For the [geodesic test](band_contact.md) we need
\(0<K<K_e\), hence
\[
  1/160 < z=3m-1 < 1/2,\quad L_0=2(1-m),\quad
  a=zL_0,\quad b=(6-8m)/z,\quad \omega=\sqrt{b-1/4}.
\]
The letter \(b\) here is an oscillator coefficient. We give
explicit enclosures at a late cut \(t=T\) for the auxiliary Jacobi
field, the two omitted integrals and the curvature quotient.
The estimates are uniform in this entire angular range. They require
only state and first-variation data at the cut. The final curvature
bound in §4 still needs estimates on the finite segment.
An alternative [early graph test](finite_tail.md) works with
[finite integration on nonconstant strips](finite_transport.md).

## 1. Variables and entry test

Write \(y=\log(t/T)\). A dot is a \(y\) derivative and a prime is a
\(t\) derivative. Set
\[
\begin{aligned}
 r&=R/(at^2)-1,& s&=R'/(at)-2,\\
 u&=U-\log(m^3L_0),& p&=\dot u,\\
 e&=E-\log m,& v&=\dot e,&
 h&=(\omega e,v+e/2).
\end{aligned}
\]
Use the Euclidean norm on the oscillator pair \(h\). On a regular
stable shot take a cut satisfying
\[
 |r(0)|,|s(0)|\le10^{-4},\quad |h(0)|\le10^{-5},\quad
 0\le-u(0)\le4\cdot10^{-12},\quad 0\le p(0)\le2\cdot10^{-11}.       \tag{1}
\]
The argument 0 here means \(t=T\). Every such shot admits these cuts
by the [stable expansion](contact_integral.md#2-a-linear-field-from-infinity).
In particular (1) is a finite test, with no assumed bound on the future
orbit apart from convergence to the stable end.

With \(D\) the potential in [the action](contact_integral.md#1-a-coordinate-for-the-angular-energy),
let \(F=D_U/a-2,\ G=D_E/(6a)-be\), functions of \((u,e,\theta)\)
with \(\theta=\log\sqrt z\). These local letters \(F,G\) denote
neither the residual nor the original warp factor. The equations become
\[
\begin{aligned}
 \dot r&=s-2r,&\dot s&=-s+F,&\dot p&=p-3v^2,\\
 (2+s)p&=D/a+3(1+r)v^2,&
 (1+r)\dot v&=-(1+s-r)v-be-G.
\end{aligned}                                                     \tag{2}
\]
For \(x=\omega e\), subscripts \(x\) below mean derivatives at fixed
\(\theta\); subscripts \(\theta\) mean derivatives at fixed \(u,e\).
On \(|x|\le10^{-5},\ |u|\le10^{-10}\) we have
\[
\begin{array}{ll}
 |F_u|\le3000,\quad |F_x|\le80,&
 |G_u|\le300,\quad |G_x|\le.001,\\
 |F_\theta|\le4000|u|+450|x|,&
 |G_\theta|\le1800|u|+40x^2,\\
 D/a\ge 2.9 x^2-3|u|.&
\end{array}                                                       \tag{3}
\]
Here and below the decimals in bounds are rational. For verification
write
\[
 D/a=\sum_{j=1}^4 c_j\exp(\alpha_j u-\beta_j e),\qquad
 zc=(6m,-4,L_0,2-4m),\quad
 \alpha=(1,1,2,-1),\quad\beta=(2,3,6,0).
\]
In taking \(u,x\) derivatives each \(x\) derivative contributes
\(-\beta_j/\omega\). After a \(\theta\) derivative at fixed \(u,e\),
use \(z\partial_\theta c=(-4,8,-8/3,-4/3)\) instead. Every exponential
is at most \(1.001\). Bounds on \(1/(z\omega^j)\) for \(0\le j\le3\)
are \(160,7,.54,.29\), since \(z^2\omega^2=z(40-35z)/12\)
is concave with minimum at an endpoint. We also use
\[
 1.9<\omega<24,\quad b/\omega<25,\quad |b_\theta|/\omega<50,
 \quad |v|\le1.04|h|,\quad |h|^2\le1.3(x^2+v^2).
\]
At \(u=e=0\), \(F=G=G_x=0,\ F_x=-6L_0/(z\omega),\
G_u=-L_0/z\). Taylor bound \(F_x,G_u,G_x\) from these values,
and expand \(G_\theta\) at \(u=0\) to first order in \(x\),
where both value and slope vanish. Finally \(D/a\) has zero value
and \(x\) derivative at the center, its \(xx\) derivative there
is \(6b/\omega^2\ge6\), and \(|2+F|\le3\) throughout the box.
These calculations give (3) by the exact [coefficient checks](bend_tail.py).

**Alternative entry test.** To avoid resolving the tiny equilibrium
volume deficit and velocity in (1), retain its two radial bounds
and require only
\[
           |h(0)|\le10^{-6},\qquad |u(0)|\le10^{-4}.
\]
Indeed on this larger volume range the exponential bound \(1.001\)
and bounds for \(F_u,F_x\) in (3) still hold, so \(2+F>1.69\).
At \(u=0\) the \(xx\) derivative of \(D/a\) is at most \(6.42\)
since its central value is at most \(6.4\). By stability \(p\ge0\)
and \(u\le0\). At the cut (2) yields
\[
   (2+s)p+1.69 |u| \le 3.21 x^2+3(1+r)v^2
     \le (3.21+3.001\cdot1.04^2)10^{-12}.
\]
Thus the remaining two bounds in (1) follow automatically.

**No exit.** Put \(\rho=4\cdot10^{-12}\). By \(U''=-3(E')^2\)
and convergence, \(p\ge0,\ -\rho\le u\le0\) and
\(\int_0^\infty p\,dy\le\rho\). Thus \(\dot p\le p\)
gives \(p(y)\le6\rho\) for all \(y\ge0\). Up to any first exit from
\(|h|\le10^{-5},\ |r|,|s|\le.001\), integrate the first two
equations of (2). The forcing in \(\dot s\) is bounded by
\(3000\rho+80\cdot10^{-5}\). This keeps \(|s|<.001\), hence
\(|r|<.001\). By (2) and (3)
\[
  |h|^2\le 1.3\big((2.001)6+3\big)\rho/2.9 < (6\cdot10^{-6})^2.
\]
In particular the same strict inequality holds initially, and there
is no first exit.

## 2. Weighted bounds on the trajectory and its tangent

Write \(\|f\|_\lambda=\sup_{y\ge0}e^{\lambda y}|f(y)|\),
\(\delta=1/4\), and \(A=\min(10^{-5},2|h(0)|)\).
The oscillator satisfies
\[
 \dot h=\begin{pmatrix}-1/2&\omega\\-\omega&-1/2\end{pmatrix}h
                 +(0,f),\qquad
 (1+r)f=-(s-2r)v+bre-G.
\]
The homogeneous propagator has norm \(e^{-y/2}\). The forward
convolution has norm at most 4 in weight \(\delta\).
The norms below are finite before absorption. Indeed the
[stable expansion and its derivatives](contact_integral.md#3-eliminating-the-second-shooting-variation)
give \(v=O(t^{-1/2})\) and
\(\partial v=O(t^{-1/2}(1+\log^2 t))\) for a tangent variation.
Integration from infinity gives the same bounds for \(e,\partial e\),
after subtracting the varying equilibrium. The differentiated
asymptotics hold locally uniformly along a smooth stable family,
so differentiation commutes with that integral and with (4).
The weighted bounds for \(\partial r,\partial s\) then follow
from the two forward radial equations.
Integrating the volume equations backwards gives
\[
 p(y)=3\int_0^\infty e^{-\tau}v(y+\tau)^2\,d\tau,\qquad
 u(y)=-3\int_0^\infty(1-e^{-\tau})v(y+\tau)^2\,d\tau .             \tag{4}
\]
For a source in weight \(\lambda>0\) the latter integral without
the factor 3 has norm \(1/(\lambda(1+\lambda))\).
Use one unweighted factor \(|h|\le10^{-5}\) to get
\(\|u\|_\delta\le10.5\cdot10^{-5}\|h\|_\delta\). Put
\(c=.003(1.04)+.025+.001\). Then
\[
 \|f\|_\delta\le(c+300\cdot10.5\cdot10^{-5})\|h\|_\delta/.999
                 <\|h\|_\delta/16
\]
for nonzero amplitude. Absorbing the convolution and using (4) again,
\[
 \|h\|_\delta\le A,\quad \|u\|_{2\delta}\le4.4 A^2,\quad
 \|\dot v\|_\delta\le27A,\quad\|\dot v-v\|_\delta\le29A.          \tag{5}
\]

Let \(\partial\) be any first variation tangent to the stable
surface at the initial data. Hold \(t,T\) fixed. Denote
\[
 j=(\omega\partial e,\partial v+\partial e/2),\quad
 \lambda=|\partial\theta|,\quad R_0=\max(|\partial r(0)|,|\partial s(0)|),
\]
\[
 J=2\big(|j(0)|+130 A R_0+210 A\lambda\big),\qquad
 W=R_0+110 J+800 A\lambda .
\]
The weight \(\omega\) in \(j\) is frozen at the reference point,
whereas \(\partial e=\partial E-\partial\log m\) includes the
equilibrium derivative. We claim
\[
 \|j\|_\delta\le J,\quad
 \max(\|\partial r\|_\delta,\|\partial s\|_\delta)\le W,\qquad
 \|\partial u\|_{2\delta}\le9 A J.                                \tag{6}
\]
To verify it write \(J_*,W_*\) for the actual first two norms.
Differentiate (4) to get the last estimate with \(J_*\).
By (3), \(\|F_\theta\|_\delta\le500A\), so the equations for
\(\partial s,\partial r\) give
\[
 W_*\le R_0+110J_*+800A\lambda .
\]
Indeed the first convolution has norm \(4/3\). For \(\partial r\)
the sharper bound \(\max(R_0,\|\partial s\|_\delta/(2-\delta))\)
follows by keeping the decaying initial term.
The oscillator for \(j\) has the same frozen matrix and forcing
\[
\begin{aligned}
 (1+r)f_1={}&-(s-2r)\partial v+br\partial e
     -G_e\partial e-G_u\partial u-(G_\theta+b_\theta e)\partial\theta\\
     &-(\partial s-\partial r)v-\partial r\,\dot v .
\end{aligned}
\]
By (3) and (5),
\[
 .999\|f_1\|_\delta\le (c+2700 A)J_*+30 A W_*+51 A\lambda.
\]
In \(J_*\le |j(0)|+4\|f_1\|_\delta\) the resulting coefficient of
\(J_*\) is less than \(1/2\), proving (6).

## 3. Enclosing the auxiliary field at the cut

For the [normalized solution of the homogeneous Jacobi equations](contact_integral.md#2-a-linear-field-from-infinity)
use
\[
 \eta=aT^2 n,\qquad q=aT^2\ell,\qquad
 w=(\omega\eta,\dot\eta+\eta/2),\qquad N=\|w\|_{2+\delta}.
\]
The weights are below those in the asymptotic construction, so \(N\)
is finite. The volume and radial Jacobi equations read
\[
 \ddot q-\dot q=-6v\dot\eta,\qquad
 \ddot M-\dot M=e^{2y}(F_u q+F_e\eta).
\]
Solve both equations from infinity. For a source in weight
\(\lambda>0\), the solution vanishing at infinity and its derivative
cost \(1/(\lambda(1+\lambda))\) and \(1/(1+\lambda)\) in that weight.
Thus
\[
\begin{aligned}
 \|q\|_{2+2\delta}&\le .75 A N,&
 \|\dot q\|_{2+2\delta}&\le 2 A N,\\
 \|M-1\|_\delta&\le260 N,&
 \|\dot M\|_\delta&\le65 N.
\end{aligned}                                                     \tag{7}
\]
For the radial estimates use \(|F_e|/\omega\le80\), so the
source has norm at most \((3000\cdot .75 A+80)N\).

The oscillator for \(w\) has forcing
\[
\begin{aligned}
 (1+r)f_2={}&-(s-2r)\dot\eta+br\eta-G_e\eta-G_u q\\
     &-e^{-2y}\big(\dot M v+M(\dot v-v)\big).
\end{aligned}
\]
Backward convolution from infinity costs \(1/(3/2+\delta)\)
in weight \(2+\delta\). The terminal homogeneous contribution
vanishes by the faster decay. By (5) and (7)
\[
 .999(3/2+\delta)N\le
    cN+300\cdot .75 A N+65 N\cdot1.04 A+(1+260 N)29A .
\]
Consequently **\(N\le N_*=20A\)**. In particular, with
\(C_*=N_* /(aT^2)\), the starting box for a backwards calculation is
\[
\begin{aligned}
 |M(T)-1|&\le260N_*,& |T M'(T)|&\le65N_*,\\
 |\ell(T)|&\le .75 A C_*,& |T\ell'(T)|&\le2 A C_*,\\
 |n(T)|&\le C_* /\omega,& |Tn'(T)|&\le1.04 C_* .
\end{aligned}                                                     \tag{8}
\]
Here the argument \(T\) denotes the original time \(t\).
These bounds enclose the normalized solution itself. Imposing
zero errors in (8) would in general change the normalization data.

## 4. Explicit errors in the curvature quotient

Write \(I_{>T},B_{>T}\) for the tails of the [first-variation
integrals](contact_integral.md#3-eliminating-the-second-shooting-variation).
Use \(k_1=\partial K\), \(H=\partial E\), \(Z=\partial U\)
and write \(\partial R\) for the first variation called \(N\)
in the integral formula. Set
\[
 Z_*=2\lambda+9 A J,\qquad H_*=\lambda+J/\omega .
\]
We have \(|Z|\le Z_*, |H|\le H_*\) and
\(|\partial R|\le at^2(W+2.1\lambda)\), since
\[
 |\partial_\theta\log m|\le1,\quad
 |\partial_\theta\log(m^3 L_0)|\le2,\quad
 |\partial_\theta\log a|\le2 .
\]
For instance \(m_\theta/m=2z/(1+z)\le2/3\), and
\(\partial_\theta\log(m^3L_0)=(3-m/(1-m))m_\theta/m\).
Also \(H'=(\partial v)/t\).
The following two quantities suffice:
\[
\begin{aligned}
 |I_{>T}|&\le E_I=\frac{11 A N_*}{aT},\\
 |B_{>T}|&\le E_B=\frac1T\left[
 5 J^2+9 N_* J(W+2.1\lambda)
  +\frac{21 N_*}{a}(.75 A+3/\omega)(Z_*+3H_*)^2
  +\frac{22 A N_*}{a}|k_1|Z_*\right].
\end{aligned}                                                     \tag{9}
\]
Indeed \(e^{-U}\le21\) since \(m^3 L_0\ge4/81\).
The \(\ell\) bound integrates in \(dt=T e^y\,dy\) at cost
\(T/(1+2\delta)\), which gives the first estimate and the last
term of the second. For the two velocity terms of \(B\), the decay
after including \(dt\) is at least \(e^{-(1+2\delta)y}\).
The coefficients are bounded by
\(6(1+260 N_*)1.04^2/(1+2\delta)<5\) and
\(12(1.04)^2/(1+2\delta)<9\).
For the third differential term \(C\), the absolute bounds on
\(6GL,4L,8L^2,K e^{-U}\) are \(4,6,15,1\), respectively,
using (1)–(5). The factor \(26/(1+\delta)<21\) comes from
integrating the slower \(n\) decay. This proves (9).

In the Euclidean initial coordinates of [the bending condition](band_contact.md#4-a-test-with-only-first-variations),
let \(\mathfrak n_{\le T},\mathfrak b_{\le T}\) be the
[covector and bilinear form](contact_integral.md#5-a-common-integral-formula-for-the-curvature-tests)
using the actual auxiliary field, with just \(I,B\) truncated at \(T\).
The field can be enclosed by (8) and backwards integration.
For a unit tangent \(\xi\), compute (9) for \(\partial=\partial_\xi\).
The denominator below must be strictly positive. Then
\[
 \boxed{
 |{\rm II}(\xi,\xi)|\le
 \frac{|\mathfrak b_{\le T}(\xi,\xi)|+E_I |K_{\xi\xi}|+E_B}
 {|\mathfrak n_{\le T}|-E_I|dK|}.}
\]
The \(K_{\xi\xi}\) term is taken on a straight line in these
coordinates. The truncated covector also gives the necessary
tangency test \(|\mathfrak n_{\le T}(\xi)|\le E_I|k_1|\).
The proof is the triangle inequality applied to the two exact
formulas. This avoids a positivity assumption on a particular
component of the normal.

For every fixed stable shot and tangent, (5) and the differentiated
stable asymptotics give \(A,J,R_0\to0\) as \(T\to\infty\).
The true limiting denominator is nonzero, so the exact truncated
test converges to the absolute curvature. The error of a numerical
enclosure of the finite segment and of the backward integration
is separate. No uniform finite-segment bound, uniform cut time or
global bound of 120 is proved here.

## 5. Forward computation of both finite terms

There is an alternative to backward integration to the singular
axis. It replaces the finite part of the curvature calculation by
first-variation transport and quadrature. It also makes the boundary
term at the cut explicit.

For arbitrary linear variations use the phase vector
\(V=(N,N',Z,Z',H,J_f)\), with
\(J_f=RH'+NE'\). In this section \(N\) denotes a variation of \(R\),
as in the [integral proof](contact_integral.md#3-eliminating-the-second-shooting-variation).
With angular forcing \(\kappa\), the first-variation equations are
\[
\begin{aligned}
 N''&=D_{UU}Z+D_{UE}H-e^{-U}\kappa,& Z''&=-6E'H',\\
 H'&=(J_f-NE')/R,& J_f'&=-(D_{EU}Z+D_{EE}H)/6 .
\end{aligned}                                                     \tag{10}
\]
We use these linear equations also on test vectors without the
linearized energy constraint. Let \({\cal P}(T,t)\) be the
fundamental matrix for \(\kappa=0\). Write
\[
 \Omega_t(V)=MZ'-M'Z+\ell N'-\ell'N-6nJ_f+6H(Rn'+ME').
\]
Substitution gives \((\Omega_t(V))'=-e^{-U}\ell\kappa\)
without using the energy constraint. Take \(V_\zeta\) with
\(\kappa=K_\zeta\) and data
\((0,0,(U_i)_\zeta,\pi_\zeta,(E_i)_\zeta,0)\) at the axis,
for an arbitrary initial-data direction \(\zeta\). Take
\(V_{\rm ax}\) with all these subscripts replaced by \(\xi\xi\),
including the angular forcing, keeping (10) linear.

For the tangent \(\xi\), use \(N,Z,H\) from \(V_\xi\) and
write the cubic expression of the integral proof as
\(C=C_\ell\ell+C_n n\). Form the phase vector
\[
 W_f=\left(0,-C_\ell-2k_1e^{-U}Z,0,\
      6(H')^2-12NH'E'/R,\ 2NH'/R,\ C_n/6\right).
\]
Then \(\Omega_t(W_f)\) is exactly the integrand defining \(B\),
including \(12n'NH'\). By invariance of \(\Omega\) on homogeneous
solutions and integration of (10),
\[
\begin{aligned}
 V_b&=V_{\rm ax}(T)-\int_0^T{\cal P}(T,t)W_f(t)\,dt,\\
 \mathfrak n_{\le T}(\zeta)&=\Omega_T(V_\zeta(T)),&
 \mathfrak b_{\le T}(\xi,\xi)&=\Omega_T(V_b).
\end{aligned}                                                     \tag{11}
\]
The axis data in (10) give regular solutions. Indeed the simple-pole
residue has only rows \(H,Z'\), acting through \(J_f-NE'(0)\),
and squares to zero. Its kernel contains the specified axis data.
Conjugation by \(I+\mathcal N\log t\) for this residue \(\mathcal N\)
leaves integrable coefficients and bounded limits in the conjugated
system. Thus \({\cal P}(T,t)=O(1+|\log t|)\) at fixed \(T\).
For the prescribed solutions the error from the data is
\(O(t(1+|\log t|^3))\), so \(N=O(t^2)\), \(J_f=O(t)\)
and \(H'\) is bounded by (10). This justifies the axis evaluation
and convergence of the integral in (11).

As a check, if actual second variations are used instead, the last
component of \(V_b\) is
\[
                 R H_2'+N_2 E'+2NH'
\]
by (10) with the source \(-W_f\). The other components are the
ordinary second variations. The last component therefore includes
the contribution \(-12 n(T)N(T)H'(T)\) in \(\Omega_T(V_b)\).
This term must be added when using the uncorrected second flux,
and is already included in (11).

For explicit bounds using (8) write
\[
\begin{aligned}
 {\cal E}(V)={}&260N_*|Z'|+65N_* |Z|/T
       +.75 A C_* |N'|+2A C_* |N|/T+6 C_* |J_f|/\omega\\
     &+\frac6T\big(1.04 N_*(1+|r(0)|)+(1+260N_*)|v(0)|\big)|H|.
\end{aligned}
\]
Here \(r(0),v(0)\) refer to the cut in log time. For every
phase vector at \(T\), \(|\Omega_T(V)-V_{Z'}|\le{\cal E}(V)\).
Thus any unit \(\zeta\) gives the explicit curvature upper bound
\[
 \boxed{\quad
 \frac{|(V_b)_{Z'}|+{\cal E}(V_b)+E_I|K_{\xi\xi}|+E_B}
 {|(V_\zeta(T))_{Z'}|-{\cal E}(V_\zeta(T))-E_I|K_\zeta|}
 \quad}                                                        \tag{12}
\]
whenever the denominator is positive. The first-variation tangent
condition also requires
\(|(V_\xi(T))_{Z'}|\le{\cal E}(V_\xi(T))+E_I |k_1|\).
In using (12) the finite transport, quadrature and entry inequalities
must all be validated. Formula (12) by itself supplies no uniform
estimate on the resulting finite data.

**Sharp limit of the test.** For fixed tangent \(\xi\) the error
\({\cal E}(V_b)\) tends to zero. Indeed write the second variation
as a stable projected second variation plus a linear variation,
as in the [integral proof](contact_integral.md#3-eliminating-the-second-shooting-variation).
In the order of components in (10), this gives sizes
\(O(T^3),O(T^2),O(T),O(1),O(T),O(T^2)\). For the last component
use \(E'=O(T^{-3/2})\) and the tangent bounds on \(N,H'\) in the
flux correction. These same sizes hold on any linear variation,
uniformly over unit directions by linearity in a fixed finite
dimension. Substitution in \({\cal E}\) gives \(O(A)\).
Consequently for exact finite data choosing \(\zeta\) to maximize
\(|(V_\zeta(T))_{Z'}|\) gives a denominator tending to
\(|\mathfrak n|\) and the quotient (12) tends to the true absolute
curvature. This maximizer can be computed by normalizing the
three \(Z'\) components from the initial coordinate basis.
Thus every *strict* pointwise bound on curvature can in principle
be witnessed at a finite cut without integrating the adjoint.

## 6. A signed bound without a denominator estimate

For [the one-sided test](bend_normal.md) we want an upper bound
\(k=\mathrm{II}(\xi,\xi)\le m_*\) for a positive threshold \(m_*\).
Write \(\Lambda=|\mathfrak n|>0,\ \nu=\mathfrak n/\Lambda\).
For any initial-data vector \(\zeta\) with \(\nu\cdot\zeta\le1\) form
\[
   (V,q)=(V_b,K_{\xi\xi})+m_*(V_\zeta(T),K_\zeta).
\]
For example take \(|\zeta|\le1\), or \(e(g)/v_*\) for an upper
bound \(v_*>0\) on \(\nu\cdot e(g)\). One can choose a different
comparison vector in each parameter box. The following signed
bound uses a single combination **before** taking absolute values:
\[
 \boxed{\quad
 \Lambda(m_*-k)\ \ge\
 V_{Z'}-\mathcal E(V)-E_I|q|-E_B. \quad}                       \tag{13}
\]
A nonnegative right side proves the desired upper bound, with no
separate estimate on \(\Lambda\). In fact the exact quantity being
bounded from below is
\[
 \Omega_T(V)-q I_{>T}-B_{>T}
      =\mathfrak b(\xi,\xi)+m_*\mathfrak n(\zeta)
      =\Lambda(m_*\nu\cdot\zeta-k).
\]
This follows from (11) and the signs of the two omitted integrals.
It proves (13) by the bound on \(\Omega_T\) in §5.

**Preserving cancellations.** Add arbitrary multiples of any pairs
\((V_j,q_j)\) with \(\Omega_T(V_j)-q_j I_{>T}=0\) before using (13).
There are four readily available choices.

* Take the pairs for two tangent directions. One is \(\xi\) itself.
  For the projected unit direction with \(0<\nu\cdot e(g)<1\)
  the second can be \(\xi\times e(g)\), since \(\nu\) is in the
  span of the two factors.
* Take time translation and dilation with \(q_j=0\), evaluated at \(t=T\).
  With \(J_0=RE'\), their phase vectors are
  \[
  (R',R'',U',U'',E',J_0'),\qquad
  (tR'-2R,tR''-R',tU',tU''+U',tE',tJ_0'-J_0).
  \]
  These solve (10) by differentiating the translated solution and
  \((R(\alpha t)/\alpha^2,U(\alpha t),E(\alpha t))\) at \(\alpha=1\).
  Both pairings are constant and tend to zero by the stable decay.

**Exact box optimization.** The checker takes a center and seven
nonnegative radii for the phase and angular components of each pair.
For coefficients \(b_j\) the combined center is \(c+\sum b_j c_j\)
and the radii are \(d+\sum|b_j|d_j\). For the six components other
than \(Z'\) use the absolute center plus radius. For \(Z'\) use
the lower endpoint in both occurrences in (13), since
\(x-260N_*|x|\) is increasing by (8). This is the minimum of the
right side over that box.

The resulting lower bound is piecewise affine in the \(b_j\).
On each closed orthant partition further at zero of the other six
centers and at zero of the lower \(Z'\) endpoint. Every nonempty
cell is a polyhedron containing no line, and the objective is bounded
above there by the same true pairing for all \(b_j\). Hence a maximum
occurs at a vertex. The routine `optimized_margin` enumerates these
intersections using rational arithmetic. Including extra intersections
from other orthants is harmless since it evaluates the actual bound
at every candidate. Optimality here concerns only the given boxes
and zero-pairing directions.

**Sharpness.** With exact finite data and no added pairs, choosing
\(\zeta=\nu\) makes (13) tend to equality by the estimates after
(12). Equivalently use the maximizing direction from §5 with the
positive choice of sign, which tends to \(\nu\). The optimized
lower bound has the same limit by squeezing. This makes (13)
applicable even when the negative curvature has large magnitude.

**A numerical upper bound at a cut.** If a value for the upper
bound itself is wanted, use the same finite data with three linear
directions \(i\) from the initial coordinate basis. For a phase
and angular pair put
\[
 D_T(V,q)=V_{Z'}\ \pm\ (\mathcal E(V)+E_I|q|),
\]
where the sign denotes a closed interval. Form
\[
 [a_i,b_i]=D_T(V_i(T),K_i),\qquad
 [p_-,p_+]=-D_T(V_b,K_{\xi\xi})+[-E_B,E_B].
\]
Use outward enclosures for the finite data as well. These intervals
contain \(\mathfrak n_i\) and \(-\mathfrak b(\xi,\xi)\) respectively.
Therefore, with
\[
 L^2=\sum_i\max(0,a_i,-b_i)^2,\qquad
 U^2=\sum_i\max(|a_i|,|b_i|)^2,
\]
we have \(L\le\Lambda\le U\). For \(L>0\) the **signed upper bound** is
\[
 \boxed{\qquad
 k\le
 \begin{cases}
     p_+/L& p_+\ge0,\\
     p_+/U& p_+<0 .
 \end{cases} \qquad}                                           \tag{14}
\]
For the lower bound divide \(p_-\) by \(L\) if negative and \(U\)
otherwise. The same interval division on the three linear entries
encloses \(\nu\). Thus one can first enclose the normal, then
enclose the projected tangent and compute its own tail budget
and quadratic pair. The \(E_B\) error is used only on this second pass.
All four intervals can also be evaluated using the sharper endpoint
rule for \(Z'\) above. The directly combined test (13) may succeed
even when the intervals in (14) lose too much information.

## Arithmetic replay

Run from the problem root with Python 3.9+.

~~~sh
python3 -B research/detached/general/bend_tail.py
~~~

The [rational checker](bend_tail.py) checks the majorants and
absorption margins. Its function `budget` returns \(E_I,E_B\) and
the six right-hand sides in (8), in row order. Supply \(T\),
positive lower bounds on \(a,\omega\), and nonnegative upper bounds
on \(|h(0)|,|j(0)|,R_0,\lambda,|k_1|\), respectively. Use exact
rationals or decimal strings for rational inputs. It assumes (1)
and does no integration. The function `curvature_upper` uses
these outputs and componentwise bounds for \(V_b,V_\zeta(T)\)
to evaluate (12), returning `None` if the normal lower bound fails.
It takes an **upper** bound on \(a\) to bound \(R(T)\) in (8).
A different lower bound on \(a\) in `budget` just enlarges the
resulting error. The signed routines `signed_margin` and
`optimized_margin` evaluate (13) with the same budget. They require
the user to supply enclosures of the combined finite data and any
zero-pairing directions. The routine `signed_enclosure` implements
(14) using rational bounds and outward dyadic square roots. Omit
the quadratic pair for a normal-only estimate. It returns `None`
for unresolved intervals when the lower norm bound vanishes.
The checker includes synthetic tests of
the optimization and comparison against all 128 corners of a box.
The estimates are outside Lean.
