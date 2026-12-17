# A scalar upper bound for normal curvature from forward variations

Measure the stable surface in \(y=(2\log g,P,D)\), as in the
[geodesic criterion](band_contact.md). Let \(\xi\) be a unit
surface tangent in the indicated cone \(\|\xi+e(g)\|<1/4\) over
(1) and (1a) there. Take a regular nonconstant half-line and use
its oriented normal \(\eta=\mathfrak n/|\mathfrak n|\), from
[the first-variation formula](contact_integral.md#5-a-common-integral-formula-for-the-curvature-tests).
All curvatures below refer to this surface of initial data.

**Result.** The signed normal curvature is an explicit axis term
of absolute value at most \(4\) plus a single scalar moment (8).
Thus a bound of \(116\) on the absolute normalized moment would
suffice. There is also a finite-cut upper bound (12) with a residual
version (13). It uses only
forward first variations, two solutions of a scalar homogeneous
equation and the [explicit tail estimates](bend_tail.md). In
particular it requires no backwards integration from a late cut,
and no estimate of a second shooting variation. For each fixed shot
and tangent the bound can be made arbitrarily close to the actual
absolute curvature. A uniform value below \(120\) on the search set
has **not** been established. These arguments are outside Lean.

## 1. Notation and the axis cancellation

Use the time \(t\), action and fields \(R,U,E\) of
[the integral proof](contact_integral.md#1-a-coordinate-for-the-angular-energy).
To separate the initial jet \(D\) from the potential, write
\[
 \begin{aligned}
 d&=6e^{U-2E}-4e^{U-3E}+e^{2U-6E}+e^{k-U},
       & k&=\log K,\quad j=e^{k-U},\quad J(t)=\int_0^t j,\\
 p&=U',\qquad e=E',\qquad r=R',& w&=e/p .
 \end{aligned}
\]
The lower-case scalar \(e\) here is separate from the unit vector
\(e(g)\) specifying the tangent cone. We have
\[
    p'=-3e^2,\quad r'=d_U,\quad (Re)'=-d_E/6,\quad rp-3Re^2=d.
\]
In particular \(p=3\int_t^\infty e^2>0\) by nonconstancy.
Write \((N,Z,H)=\partial_\xi(R,U,E)\) at fixed \(t\),
\(\lambda=\partial_\xi k\), and \(W=(Z,H,\lambda)\).
For example \(d_{WW}\) is the ordinary Hessian of \(d(U,E,k)\)
on this vector, including \(j(Z-\lambda)^2\) from the last term.
Let \(L\) denote the differential of the initial log coordinates,
\[
 L= \frac{\partial(U_i,E_i,k)}{\partial y}
  =\begin{pmatrix}
    1&1/P&0\\
    1/2&0&0\\
    1/2&1/P&1/D
   \end{pmatrix},\qquad
 b_\xi=(0,\xi_P^2/P,\xi_D^2/D).
\]
The second derivative of these coordinates on the straight initial
line is \(-L b_\xi\).

Take the normalized Jacobi solution \(M,\ell,n\) of
[the backward problem](contact_integral.md#2-a-linear-field-from-infinity)
for the derivation. No assumption on the sign of \(M\) is needed.
Let \(I,B_{\rm raw}\) be the original integrals there with
\(k_1=K\lambda\). Write \(M_0=M(0)\), \(M_1=M'(0)\), and
\(\sigma_0=\lim_{t\to0}(Rn'+Me)\). Since \(\pi=d(U_i,E_i,k)\),
the normal is \(\mathfrak n=L^\top(A,B,C)^\top\) where
\[
  A=M_0 d_U(0)-M_1,\quad B=M_0 d_E(0)+6\sigma_0,\quad
  C=M_0 j(0)-KI .                                               \tag{1}
\]
Define
\[
   \mathcal B=6M(H')^2+12n'NH'-\ell d_{UWW}-n d_{EWW}.
\]
Here \(\int\mathcal B=B_{\rm raw}+K\lambda^2 I\), since the last
exponential in \(d_{UWW}\) contributes \(-j(Z-\lambda)^2\).
Thus the signed curvature \(\kappa=-\mathfrak b(\xi,\xi)/|\mathfrak n|\)
satisfies
\[
 \kappa=\eta\cdot b_\xi+
     \frac{\int_0^\infty\mathcal B\,dt-M_0 d_{WW}(0)}
          {|\mathfrak n|}.                                      \tag{2}
\]
This is just the chain rule for the first-variation formula.
The apparently large explicit axis Hessian in the numerator
will cancel exactly.

Indeed \(\xi_P,\xi_D<0\) in the tangent cone, since both positive
components of \(e(g)\) exceed \(1/4\). As \(P,D\ge1/8\),
the diagonal matrix \(D_*=\operatorname{diag}(0,-\xi_P/P,-\xi_D/D)\)
has spectrum in \([0,8]\). Then
\[
   |\eta\cdot b_\xi|
    =|\eta\cdot(D_*-4\,{\rm Id})\xi|\le4                       \tag{3}
\]
by \(\eta\cdot\xi=0\). This estimate includes tangents with nonzero
warp component. In fact (1)–(2) and (4)–(13) apply to any unit
tangent. Only the sharpness proof in §5 needs
\(\lambda\ne0\). For (3) on another cone, replace 4 by half
the spectral diameter of \(D_*\), by subtracting the midpoint
scalar matrix. This is at most \(\sqrt{P^{-2}+D^{-2}}/2\) by
Cauchy–Schwarz even when the two components have opposite signs.
See also the [larger cone estimates](bend_normal.md).

## 2. The scalar Jacobi equation

For a linearized solution put
\[
 \beta=pN-rZ+2RZ'+6ReH,\quad h=H-wZ,\quad
 \mathcal L h=(Rh')'+V h,\quad
 V=d_{EE}/6+2w d_E+6d w^2 .
\]
Differentiation gives \(\beta'=\lambda j\) on the linearized energy
constraint, so \(\beta=-Z(0)+\lambda J\) for regular shots.
Solving the flux equation for \(N\) and varying the \(E\) equation
gives
\[
 N=rZ/p-2R(Z/p)'-6Rwh+\beta/p,\qquad
             \mathcal L h=-(w\beta)'.                         \tag{4}
\]
One can check this by substituting \(H=h+wZ\) and the displayed \(N\)
in \((RH'+Ne)'=-(d_{EU}Z+d_{EE}H)/6\), using \(Z''=-6eH'\).
This is the fixed-volume Jacobi reduction in action time, related
to [the fixed-\(K\) formula](../../../ADS_JACOBI.md#1-reduction-at-fixed-u).

For \(M,\ell,n\) the linearized energy and the flux both vanish.
Indeed the linearized energy is constant and tends to zero by the
decay at infinity. Then the flux is constant too, with zero limit.
Set
\[
 a=\ell/p,\qquad v=n-w\ell,\qquad q=a'+6wv .
\]
Equation (4) and \(\ell''=-6e n'\) imply
\[
 \mathcal L v=0,\qquad M=ra-2Rq+6Rwv,\qquad q'=6w'v.             \tag{5}
\]
Near the axis \(R=t+O(t^2)\), \(w\) is smooth and \(v=O(1+|\log t|)\).
In particular \(q\) has a finite limit. The flux gives \(a(0)=M_0\),
and \(B=6\lim Rv'\), since \(e(0)=-d_E(0)/6\). Differentiating \(M\)
in (5) gives
\(M'=r'a-rq-2Rq'+6R(wv)'\), so \(A=q(0)-w(0)B\).
Finally
\[
                 (aj-qJ)'=-\ell j-6v(wJ)' .
\]
Consequently at any positive cut \(T\) we have
\[
 \begin{aligned}
 B[v]&=6\lim_{t\to0}Rv',\\
 A_T[v]&=-w(0) B[v]-6\int_0^T v w',&
 C_T[v]&=6\int_0^T v(wJ)',\\
 (A,B,C)&=\mathcal M_T[v]+
       (q,0,aj-qJ)|_T-(0,0,K I_{>T}),&
 \mathcal M_T[v]&=(A_T[v], B[v], C_T[v]).
 \end{aligned}                                                 \tag{6}
\]
Here \(I_{>T}=\int_T^\infty e^{-U}\ell\). The first three linear
functionals in (6) make sense on the full two-dimensional solution
space of \(\mathcal L\), even though the last equality uses the
actual adjoint.

## 3. One scalar moment

Introduce the following quantities computed entirely from the base
trajectory and its first tangent.
\[
 \begin{aligned}
 W_2 &=2N'Z'-6R(H')^2-d_{WW},\\
 C_2(t)&=\int_0^t \big[d_{WW}-2N'Z'+12eNH'-6R(H')^2\big]\,du,\\
 \mathcal S&=(2NH'+w C_2)' + d_{EWW}/6+6wR(H')^2 .
 \end{aligned}
\]
The prime in \(\mathcal S\) uses the ODE for \(H''\), a time
derivative of a first variation. The key identity is
\[
 \mathcal B=(aW_2+qC_2+12vNH')'-6v\mathcal S .                  \tag{7}
\]
To verify it, first use the linearized equations to obtain
\(W_2'=6r(H')^2+12e'NH'-p d_{UWW}-e d_{EWW}\).
This is exactly \(\mathcal B\) evaluated on the translation
Jacobi field \((r,p,e)\). Subtract \(aW_2'\) from \(\mathcal B\)
and use \(M-ar=-2Ra'-6Rwv\), \(n'-ae'=v'+a'e\).
The product rules \(a'=q-6wv,\ q'=6w'v\) give (7).

At zero the total derivative has primitive \(-M_0 d_{WW}(0)\),
because \(N(0)=N'(0)=R(0)=C_2(0)=0\). At infinity the primitive
vanishes. In fact \(p\asymp t^{-2}\), \(w=O(t^{1/2})\),
\(w'=O(t^{-1/2})\) by the [stable estimates](../../../ADS_JACOBI.md#1-reduction-at-fixed-u)
and the change of time, or by §5 below. Thus
\(a=O(t^{-1}), q=O(t^{-2}), v=O(t^{-5/2})\).
The [tangent estimates](contact_integral.md#3-eliminating-the-second-shooting-variation)
give \(W_2=O(1),\ C_2=O(t)\) and \(\mathcal S=O(t^{1/2})\).
For the latter, \((NH')'=O(1+\log^4 t)\) suffices, by the
linearized \(E\) equation. This proves absolute convergence and
gives the claimed identity
\[
 \boxed{\displaystyle
   \kappa=\eta\cdot b_\xi-\frac6{|\mathfrak n|}
                       \int_0^\infty v\mathcal S\,dt.}           \tag{8}
\]
A family of simple upper bounds follows from (3) and Cauchy–Schwarz.
For example
\[
 |\kappa|\le4+\frac6{|\mathfrak n|}
   \left(\int_0^\infty(1+t)^3v^2\,dt\right)^{1/2}
   \left(\int_0^\infty\frac{\mathcal S^2}{(1+t)^3}\,dt\right)^{1/2}.
\]
Both factors are finite. The cut bound below keeps cancellations
between oscillations that this estimate loses.

## 4. Eliminating the unknown kernel on a finite interval

Take \(T\) satisfying [the entry conditions](bend_tail.md#1-variables-and-entry-test).
Integrate any two independent scalar solutions \(\phi_1,\phi_2\) of
\(\mathcal L\phi=0\) over \((0,T]\). For example, take the regular
solution \(\phi_1(0)=1\) and the logarithmic solution
\(\phi_2=\log t+o(1)\). These are well-defined by the regular
singular point at zero. Indeed near zero one can integrate
\(\phi_1'=-\int_0^t V\phi_1/R(t)\) from its regular initial value
and take \(\phi_2=\phi_1\int dt/(R\phi_1^2)\), with the constant
chosen to remove the finite part. Continue both by the equation,
without dividing by \(\phi_1\) at its zeros.

Solve the two linear equations for three real numbers
\(s=(s_U,s_E,s_k)\)
\[
        \mathcal M_T[\phi_i]\cdot s
                  =-6\int_0^T \phi_i\mathcal S\,dt,\quad i=1,2.   \tag{9}
\]
Any solution suffices for the bound. Equality then holds for the true
\(v\) by linearity. With \(\Pi_\xi={\rm Id}-\xi\xi^\top\), (2), (6)
and (7) give
\[
 \begin{aligned}
 |\mathfrak n|\big(\kappa-\eta\cdot(b_\xi+L^\top s)\big)
  ={}&[a(W_2-s_k j)+q(C_2-s_U+s_k J)+12vNH']_T\\
      &+B_{{\rm raw},>T}+K(\lambda^2+s_k)I_{>T}.
 \end{aligned}                                                  \tag{10}
\]
Use the [tail bounds](bend_tail.md#4-explicit-errors-in-the-curvature-quotient)
\(E_B,E_I\) on these two integrals. For the other terms use
the six bounds (8) of [the tail proof](bend_tail.md), denoted here
by \(\mu,\mu_1,l,l_1,n_*,n_1\) on the absolute values of
\(M-1,TM',\ell,T\ell',n,Tn'\), respectively.
At \(T\) set
\[
 \begin{aligned}
 a_*&=l/p,\quad v_*=n_*+|w|l,\quad
 q_*=l_1/(Tp)+6|w|n_*+3w^2l,\\
 \epsilon={}&a_*|W_2-s_k j|+q_*|C_2-s_U+s_kJ|
           +12v_*|NH'|+E_B+K|\lambda^2+s_k|E_I .
 \end{aligned}
\]
Here \(q=\ell'/p+6w n-3w^2\ell\).

A positive lower bound \(d_*\) for \(|\mathfrak n|\) is needed.
For any unit test direction \(\zeta\) in initial coordinates, take
the corresponding forward variation with subscripts \(\zeta\).
It need not be tangent. The concomitant in the
[original proof](contact_integral.md#3-eliminating-the-second-shooting-variation)
gives \(\mathfrak n(\zeta)=\Omega_\zeta(T)-\partial_\zeta K\,I_{>T}\).
Hence a possible value is
\[
\begin{aligned}
 d_*={}&(1-\mu)|Z_\zeta'|-\mu_1 |Z_\zeta|/T-l|N_\zeta'|
       -l_1|N_\zeta|/T-|\partial_\zeta K|E_I\\
 &-6n_*|RH_\zeta'+N_\zeta e|
    -6 |H_\zeta|\big[R n_1/T+(1+\mu)|e|\big] .                   \tag{11}
\end{aligned}
\]
Take the maximum over any collection of unit test directions.
All quantities on the right are at the cut or from the tail bounds.
For \(d_*>0\) we obtain
\[
 \boxed{\displaystyle
       |\kappa|\le\|\Pi_\xi(b_\xi+L^\top s)\|+\epsilon/d_* .}      \tag{12}
\]
This only uses the fact that \(\eta\) is a unit vector perpendicular
to \(\xi\). If the matrix in (9) has rank two, one can minimize the
first term over the remaining affine line in \(s\), or minimize the
entire convex right side. An interval evaluation must enclose an
actual solution of (9), for example by checking an invertible
two-by-two minor and solving with one component fixed. Small
floating-point residuals alone are insufficient for (12).

### Residual version for arbitrary coefficients

The following variant permits **any** \(s\), including \(s=0\).
It also avoids differentiating \(NH'\) and \(wC_2\). Normalize
\(R(\phi_1\phi_2'-\phi_2\phi_1')=1\), as holds for the suggested
regular and logarithmic pair. Set
\[
 \begin{aligned}
 \bar W&=W_2-s_k j,\quad \bar C=C_2-s_U+s_k J,\quad c=w(0)s_U,\\
 Y&=2NH'+w\bar C+c,\\
 d_i&=6\int_0^T\phi_i'Y
     -\int_0^T\phi_i(d_{EWW}+36wR(H')^2)
     -(s_E-c)B[\phi_i].
 \end{aligned}
\]
Since \(Y(0)=0\), the first integrand is bounded even on the
logarithmic solution. With \(d_i\) frozen at their computed
values put \(F=d_1\phi_2-d_2\phi_1\). At \(T\) write
\(z_0=RF'-6c,\ z_1=RF\). Then an alternative bound is
\[
 \boxed{\begin{aligned}
 |\kappa|&\le\|\Pi_\xi(b_\xi+L^\top s)\|+\epsilon_r/d_*,\\
 \epsilon_r&=E_B+K|\lambda^2+s_k|E_I\\
   &\quad+l\left|\bar W/p+3w^2\bar C-w z_0+w'z_1\right|
      +(l_1/T)\left|\bar C/p+w z_1\right|
      +n_*|z_0|+(n_1/T)|z_1| .
 \end{aligned}}                                                  \tag{13}
\]
To see this, the right side of (9) minus the left is
\(d_i-6\phi_i(T)Y(T)\) by parts. The linear combination for
\(v\) is \(R(vF'-v'F)-6vY\) at \(T\) by the Wronskian formula.
Add it to (10). The total terminal field contribution is
\(a\bar W+a'\bar C+v z_0-v'z_1\). Substitute
\(a=\ell/p,\ v=n-w\ell\), \(a'=\ell'/p+3w^2\ell\)
and collect the four terms to obtain (13). This bound works
even if the two rows in (9) are linearly dependent. It can be
applied directly to an exactly represented rational \(s\) chosen
using a preliminary approximate fit.

### Signed test for the projected direction

For the [one-sided witnesses](bend_normal.md) take the projected unit
direction \(\xi=(-e(g)+\mu\eta)/d_0\), where
\(\mu=e(g)\cdot\eta>0\) and \(d_0=\sqrt{1-\mu^2}>0\).
Then \(d_0=-e(g)\cdot\xi\), and knowing the tangent specifies the
normal. The signed version of (13) is
\[
        \kappa\ \le\
        \frac{(e(g)+d_0\xi)\cdot(b_\xi+L^\top s)}{\mu}
                     +\frac{\epsilon_r}{d_*} .
\]
This follows from (10) with the residual correction, keeping the
first term signed. It can be used directly against any of the
one-sided unit-direction thresholds. The interval for \(\mu\)
in that test is independent of the tail parameter denoted \(\mu\)
above.

## 5. Sharpness along a sequence of cuts

Here all asymptotics are at a **fixed** nonconstant stable shot
and a fixed tangent in the geodesic cone. This result gives no
uniform cutoff time. We prove that for arbitrarily large cuts one
can solve (9) with bounded \(s\) so that (12) tends to \(|\kappa|\).

**Fast and growing scalar solutions.** In the [half-line expansion](../../../ADS_VARIATION.md#a-half-line-formula)
the amplitude of the damped oscillator is nonzero. As
\(dt/ds_{\rm proper}=\sqrt Q/L_{\rm phys}\), with
\(L_{\rm phys}=e^{U-3E}\) tending to a positive constant, integration
gives \(t=c e^{\gamma s_{\rm proper}}(1+O(e^{-\gamma s_{\rm proper}/2}))\)
with \(c>0\). Thus
\[
 e=t^{-3/2}(f(\log t)+O(t^{-1/2})),\qquad
 p=t^{-2}(P_*(\log t)+O(t^{-1/2})),\qquad
 P_*(x)=3\int_0^\infty e^{-2u} f(x+u)^2\,du ,
\]
where \(f\) is a nonzero sinusoid. The second formula follows by
integrating \(3e^2\). The positive periodic \(P_*\) is bounded away
from zero. Consequently \(w=t^{1/2}(f/P_*+O(t^{-1/2}))\) with
periodic coefficient evaluated at \(\log t\), and \(w'=O(t^{-1/2})\)
by the base equation for \(e\).

The fast solution \(v\) in (5) is nonzero. Otherwise \(q\) and then
\(a\) vanish by (5) and their limits at infinity, contradicting
\(M\to1\). We next construct an independent scalar solution \(\psi\)
such that
\[
                   \psi=-tw+o(t^{3/2}).                         \tag{14}
\]
Allow arbitrary fixed-\(K\) linearized data on a positive time
slice. In this six-dimensional space the concomitant \(\Omega\)
is a nondegenerate skew form, since it pairs the positions
\((N,Z,H)\) against \((Z',N',-6(RH'+Ne))\), with \(R>0\).
Pairing against the translation field \((r,p,e)\) gives the
linearized energy. Pairing against
\((tr-2R,tp,te)\) gives \(t\) times that energy minus the flux
\(\beta\). These are fixed-\(K\) Jacobi fields by time translation
and dilation. The original adjoint \((M,\ell,n)\) is independent
of them, since its second component is \(O(t^{-3})\) whereas the
other two are \(p,tp\) and \(p\asymp t^{-2}\).
Thus there is a fixed-\(K\) variation with zero linearized energy,
zero flux and pairing \(1\) against the adjoint. All three
conditions persist by conservation. It need not be regular at the
axis. For this variation use subscripts \(g\) to denote growth
and take \(\psi=H_g-wZ_g\). Then \(\mathcal L\psi=0\) by (4).

For detail on the growth bound, put \(x=\log t,\ u=N_g/t^2\),
\(s=R/t^2\), with dots denoting \(x\) derivatives. The equations are
\[
 \begin{aligned}
 \ddot Z_g-\dot Z_g&=-6\dot E\dot H_g,\\
 \ddot u+3\dot u+2u&=d_{UU}Z_g+d_{UE}H_g,\\
 (\partial_x+1)(s\dot H_g+u\dot E)&=-(d_{EU}Z_g+d_{EE}H_g)/6 .
 \end{aligned}
\]
The coefficient matrix in first-order form approaches a constant
with error \(O(e^{-x/2})\), since \(s\to(3m-1)2(1-m)>0\),
\(\dot s,\dot E,\ddot E=O(e^{-x/2})\) and the potential derivatives
converge at this rate. The limit is block triangular in the order
\(Z_g,H_g,u\), with exponents \(0,1\), a conjugate pair of real
part \(-1/2\), and \(-1,-2\). Its forward propagator over length
\(x\) is bounded by a constant times \(e^x\). Variation of constants
and Gronwall with the integrable error give \(O(t)\) for the three
variables and their dot derivatives. This bound also holds for
regular test directions in (11), since varying \(K\) only adds a
bounded forcing. Substituting the bounds in the pairing with the
adjoint gives \(1=Z_g'+o(1)\), since \(M\to1\) and all other terms
decay. Thus \(Z_g=t+o(t)\), proving (14). The same estimates show
that (11) for \(\zeta\) tends to \(|\mathfrak n(\zeta)|\), since
\(\mu,\mu_1=O(T^{-1/2}),\ l,l_1=O(T^{-3}),\
n_*,n_1=O(T^{-5/2})\) by the explicit tail estimates. In particular
three coordinate tests give a positive lower bound eventually.

**The two limiting moment rows.** Since \(v\) is fast, (6) implies
\(\mathcal M_T[v]\to(A,B,C)\) and (8) gives the limiting right side
of (9). For the growing solution, \(A_T[\psi]=O(T^2)\), whereas
\(B[\psi]\) is fixed. With \(j_\infty=K e^{-U_\infty}>0\),
\(J=j_\infty t+O(1+\log t)\). Hence
\[
 C_T[\psi]=-3j_\infty(Tw(T))^2+o(T^3),\qquad
                    \int_0^T\psi\mathcal S=O(T^3).
\]
For the first relation use (14) and
\((wJ)'=j_\infty(tw)'+O(t^{-1/2}(1+\log t))\) at large \(t\).
The second uses \(\mathcal S=O(t^{1/2})\). Choose \(T\to\infty\)
with \(\log T\) fixed modulo a period of \(f\) at a point where
\(f\ne0\). After division by \(T^3\) this second moment row
converges to a nonzero multiple of \((0,0,1)\), and its right side
is bounded.

Finally, impose \(b_\xi+L^\top s=\rho\eta+\tau\xi\) in (9).
The first limiting row on the two unknowns \((\rho,\tau)\) is
\((|\mathfrak n|,0)\). The second has nonzero last component since
\((L\xi)_3=\lambda\ne0\). Indeed \(|\xi_1|<1/4\),
\(-\xi_P>4/9-1/4,\ -\xi_D>4/5-1/4\) on the cone and \(P,D\le1/2\).
Thus the linear system is eventually invertible with bounded
\(\rho,\tau,s\). Then \(\epsilon\to0\) by the bounds of §§3–4,
and (10) gives \(\rho\to\kappa\). This proves sharpness. Although
this existence proof uses the unknown \(\eta\), minimizing the
right side of (12) on the solution line uses only the forward
data. Even minimizing its first term alone works along this sequence,
since the limiting null line after applying \(L^\top\) is orthogonal
to both \(\eta\) and \(d\log K\) and cannot contain \(\xi\).
Its projected unit direction thus stays bounded away from zero,
so the minimizing \(s\) stays bounded.

## Verification and scope

The [symbolic checks](bend_energy.py) verify the differential identities
for the translation cancellation, scalar operator, flux, moments and
finite cut. Run from the problem directory with Python 3.9+ and SymPy.

~~~sh
python3 -B research/detached/general/bend_energy.py
~~~

The checker also provides `residual_upper` for (13). Supply the
`budget` output from [the tail checker](bend_tail.py), the positive
cut, a lower bound on \(d_*\), an upper bound on the projection
norm and the four absolute values multiplying
\(l,l_1/T,n_*,n_1/T\), followed by an upper bound on
\(K|\lambda^2+s_k|\). Use rational upper enclosures. The function
returns `None` for a nonpositive denominator. It performs no integration.

The scalar reduction and (12)–(13) give upper bounds at a given shot.
The asymptotic argument shows that a strict pointwise margin can
be captured with a finite cut. Neither the arithmetic checks nor
this argument evaluates the bound on the full family. In particular
it remains possible that the bound exceeds 120 somewhere in the cone.
