# Bounding the curvature contribution from the regular axis

Use the coordinates \(y=(2\log g,P,D)\), unit normal
\(\eta=\nabla F/|\nabla F|\), and direction \(e=X/|X|\) of the
[one-sided test](bend_normal.md). Write \(\xi\) for any unit tangent,
\(k=\mathrm{II}(\xi,\xi)\). The quantity being bounded is the bending of
the stable surface in these initial coordinates.

The [curvature integral](contact_integral.md#5-a-common-integral-formula-for-the-curvature-tests)
has a sparse version in the original coordinate \(x\). Its
contribution \(k_{[0,h]}\), including the axis term, satisfies
\[
              |k_{[0,h]}|\le A+B|v(h)| .                         \tag{1}
\]
Here \(v\) is a single component of the normalized linear adjoint
defined in §1. The following are uniform constants on the witness
region (1) of the one-sided test. Take any \(d\) from the table
with \(\sqrt{1-(\xi\cdot e)^2}\le d\). In particular for the
normalized projection of \(-e\) one can use any \(d\ge|\eta\cdot e|\).

| \(h\) | \(d\) | \(A\) | \(B\) |
|---|---|---:|---:|
| \(1/4\) | \(1/4\) | 1 | 1 |
| \(1/4\) | \(3/4\) | 4 | 3 |
| \(2/5\) | \(1/4\) | 12 | 8 |
| \(2/5\) | \(3/4\) | 43 | 26 |

Thus for the signed test at 165, with \(h=2/5\), it suffices to
prove \(8|v(h)|+k_{(h,\infty)}\le153\). For the test at 425 it
suffices to prove \(26|v(h)|+k_{(h,\infty)}\le382\).
Section 4 bounds these remaining expressions by finite-time data.
We have not verified either inequality over the entire witness region.

## 1. Changing coordinates in the adjoint formula

Let a prime here mean \(d/dx\). For the state \(a=(G,p,Y,W,Q,q)\)
use the [scalar equations](slope_comparison.md#2-scalar-estimates-without-inverse-powers-of-the-input-jets)
\[
 f=a'=(p,Y,GW,(-10Y-3qW)/Q,q,6G-2),\qquad
 a(0)=(g,P-2g(1-g),-S,10S/3,0,1).
\]
Write the first variation at fixed \(x\) as
\[
              u=\partial_\xi a=(H,H',B_1,C,L,L').
\]
The evolving pressure is \(\mathcal P=qp+QY-Qp^2/G+2G(1-G)\).
The map \(\Psi\) to the integral variables, with a dot meaning
\(d/dt\) for \(dt/dx=1/\mathcal L\), is
\[
\begin{aligned}
 \mathcal L&=\mathcal P/G,\quad R=Q/\mathcal L,\quad
 U=\log(G^2\mathcal P),\quad E=\log G,\qquad
 (\dot R,\dot U,\dot E)=\mathcal L(R',U',E'),\\
 K&=e^U(\dot R\dot U-3R\dot E^2-6G\mathcal L+4\mathcal L-\mathcal L^2),\\
 \Psi(a)&=(R,U,E,\dot R,\dot U,\dot E,K).
\end{aligned}
\]
Differentiation using \(f\) gives \(K'=0\) and the equations of
[the action](contact_integral.md#1-a-coordinate-for-the-angular-energy).
The [symbolic check](bend_radial.py) verifies these identities off
the axis. The \(L\) in \(u\) always denotes the variation of \(Q\).

At an arbitrary regular positive cut \(x=b\), set \(T=t(b)\) on the
reference solution. Use the linear functional
\[
 \mathcal D_T(V)=\Omega_T(V)-I_{>T}V_K,\qquad
 I_{>T}=\int_T^\infty e^{-U}\ell\,dt
\]
with the [concomitant and adjoint](contact_integral.md#3-eliminating-the-second-shooting-variation).
It gives the terminal value of \(\Omega\) on first variations.
It annihilates translations in \(t\), since the differentiated
trajectory decays in the terminal pairing. Hence one can fix \(x=b\)
and reset the integral time of the entire family there to the same
\(T\). The corresponding covector at the axis is
\(\mathfrak n=(D_y a(b))^t(D\Psi_b)^t\mathcal D_T\) in column
notation, the same oriented covector as in the integral formula.
Let \(\Lambda=|\mathfrak n|>0\). Define
\[
 z(b)=(D\Psi_b)^t\mathcal D_T/\Lambda,\qquad v=z_W/Q .
\]
As \(b\) varies, the pullback property of the linear functional,
including its annihilation of changes in time, gives \(z'=-Df^t z\).
In components this is
\[
\begin{aligned}
 z_G'&=-Wz_Y-6z_q,& z_p'&=-z_G,& z_Y'&=-z_p+10v,\\
 Qv'&=2qv-Gz_Y,& z_Q'&=W'v,& z_q'&=-z_Q+3Wv .
\end{aligned}                                                     \tag{2}
\]
In particular
\[
 v(x)=\frac{Q(x)^2}{Q(h)^2}v(h)
            +Q(x)^2\int_x^h \frac{G(t)z_Y(t)}{Q(t)^3}\,dt .       \tag{3}
\]
The dummy variable here is radial. At the axis all six displayed
variables have finite limits. Indeed \(Q(x)/x\to1\), so (3) bounds
\(|v|\) on \([x,h]\) by a constant times \(1+\sup_{[x,h]}|z_Y|\).
The remaining five equations have bounded coefficients. Integration
and Gronwall give boundedness, then finite limits for those five.
Equation (3) now gives \(v(0)=g z_Y(0)/2\).

Use subscripts on \(\eta\) for the three Euclidean components, with
0 denoting \(2\log g\). Since \(z_W(0)=0\), the axis pullback and
the translation and scaling symmetries give, at zero,
\[
\begin{aligned}
 z_Y&=\eta_D,& z_p&=\eta_P+2(1-g)\eta_D,\\
 z_G&=2\eta_0/g+(2-4g)\eta_P+(2-8g+8g^2-2P)\eta_D,\\
 z_q&=p z_p+2Y z_Y,&
 z_Q&=-p z_G-Yz_p-gWz_Y-(6g-2)z_q .
\end{aligned}                                                     \tag{4}
\]
Indeed translation of \(x\) gives \(z\cdot f=0\). Scaling to
\(G(\lambda x),Q(\lambda x)/\lambda^2\) preserves \(K\) and is the
dilation used in [the integral proof](contact_integral.md#5-a-common-integral-formula-for-the-curvature-tests).
Its terminal pairing is zero. Its initial variation of \(q\) is
\(-1\), giving the fourth identity in (4).

## 2. Two terms in the curvature integral

Take a surface geodesic in direction \(\xi\), with acceleration
\(k\eta\) at zero. Differentiate the state twice along that geodesic
at fixed \(x\), denoting the result by \(a_2\). The derivative of
\(z\cdot a_2\) is
\[
 z\cdot D^2f[u,u]=2z_Y HC-2v(LC'+3L'C).
\]
This follows directly by differentiating \(Y'=GW\) and
\(QW'+3qW=-10Y\). The other four equations are affine.
At the axis \(z\cdot a_2=k+A_0\) with
\[
 A_0=\eta_0\xi_0^2/2+g^2(z_p(0)-z_Y(0))\xi_0^2+2g z_Y(0)\xi_0\xi_P.
\]
Thus with the chosen sign,
\[
 k_{[0,h]}=-A_0-2\int_0^h[z_Y HC-v(LC'+3L'C)]\,dx,\qquad
 k=k_{[0,h]}+z(h)\cdot a_2(h).                                 \tag{5}
\]
The last term is denoted \(k_{(h,\infty)}\). No second variation
needs to be computed, by §4.

There is also a scalar form on the whole half-line. The stable
expansion gives \(Q\asymp x^2,\ p=O(x^{-3/2}),\
Y=O(x^{-5/2}),\ W=O(x^{-7/2})\), with up to two parameter
derivatives allowing factors \(O(1+\log^2 x)\). These follow by
changing from proper distance as in the [integral proof](contact_integral.md#3-eliminating-the-second-shooting-variation),
since \(x_s=\sqrt Q\asymp x\) late. With \(t\asymp x\), the decay
of \(M-1,\ell,n\) and their derivatives there, substituted into
\(D\Psi^t\mathcal D_t\), gives component bounds for \(z\) of orders
\[
            (x^{-1},1,x,x^2,x^{-3},x^{-2}) .
\]
For example the coefficient of \(\delta\dot U\) is \(O(1)\) and
the six partials of \(\dot U\) have at most these orders. Those of
\(U,E\) allow one extra power, those of \(\dot E\) obey the
displayed bounds, and those of \(R,\dot R,K\) allow three, two
and one extra powers respectively. Their coefficients have the
required decay by the concomitant. Hence \(z(b)\cdot a_2(b)\to0\).
Letting \(h\to\infty\) in (3) and (5) and changing the integration
order gives
\[
 k=-A_0-2\int_0^\infty z_Y(x)\left[
 HC-\frac{G}{Q^3}\int_0^x Q(t)^2(LC'+3L'C)(t)\,dt\right]dx .    \tag{6}
\]
Both integrals after inserting absolute values are finite. At
infinity \(LC'+3L'C=O(x^{-5/2}(1+\log^2 x))\), and at zero it is
\(O(x)\). This representation uses a single adjoint component.

## 3. Proof of the initial bound

The only input restrictions needed here are \(31/1024\le g\le171/512\),
\(31/128\le P\le1/2,\ P-g\ge1/40,\ |S|\le7/25\). They follow
from the localization in the [one-sided argument](bend_normal.md).
The following inequalities describe the exact rational
[calculation](bend_radial.py), including how it handles the
singular end. Subdivide \(g\) into the closed intervals
\([i,i+1]/256,\ i=7,\ldots,85\). In each let \(g_-,g_+\) denote
the endpoints and set
\[
\begin{aligned}
 s_*&=7/25,\quad p_+=\max(0,1/2-2g_-(1-g_-)),\\
 p_-&=\max(0,2g_+(1-g_+)-\max(31/128,g_-+1/40)),\\
 \bar G(x)&=g_++p_+x+s_* x^2/2,\\
 \theta&=1-3\max(0,\min(1/3,g_--p_-h-s_*h^2/2)).
\end{aligned}
\]
By the [scalar comparison](slope_comparison.md#2-scalar-estimates-without-inverse-powers-of-the-input-jets)
\(|Y|\le|S|\) through \(2/5\). Hence \(G\le\bar G\) and
\(Q''\ge-2\theta\). Consequently \(Q(x)\ge x(1-\theta x)\)
and \(Q(x)/(x(1-\theta x))\) is nondecreasing, by integration.
Also \(0\le xq/Q\le2\), using \(q\ge1-2x\) and the checked
\(1+\max(0,6\bar G(h)-2)h\le2(1-\theta h)\).

For nonnegative integer indices write
\[
 M_{ij}(z)=\int_0^1\frac{t^i}{1-z}
                 \left(\frac{t(1-tz)}{1-z}\right)^jdt .
\]
These functions increase weakly on \(0\le z<1\). As in the scalar
comparison, integrating \(Q b'+(j+1)q b=f\) by the factor \(Q^j\)
gives \(|b|\le x^i M_{ij}(\theta x)\) for regular data if
\(|f|\le x^i\). Apply this to \(W\) and to
\(Q W''+4qW'=(6-28G)W\), giving
\[
 w(x)=10s_* M_{02}(\theta x)\ge|W|,\qquad
 w_1(x)=\max(6,28\bar G(x)-6)w(x)M_{03}(\theta x)\ge|W'| .
\]

**Forward tangent bounds.** At zero use
\[
\begin{aligned}
 |H|&\le g_+d/2,\quad
 |H'|\le\min(1,.61+d)+g_+(1-2g_-)d,\\
 |B_1|&\le d\sqrt{1+4(1-g_-)^2+g_+^2(3/2-2g_-)^2},
 \quad L=L'=0 .
\end{aligned}
\]
Indeed \(|\xi_0|\le d,\ |\xi_P|\le\min(1,.61+d)\) and
\(\nabla_y Y(0)\) is orthogonal to \(e\). The differential
equations give
\[
 H''=B_1,\quad L''=6H,\quad B_1'=GC+WH,\quad
 QC'+3qC=-10B_1-LW'-3L'W.
\]
Use 48 equal cells of width \(\Delta=h/48\). Given nonnegative
majorants \(H_0,H_1,b_0,l_0,l_1\) at a left endpoint for the five
variables \(H,H',B_1,L,L'\) in absolute value, write at the right
endpoint \(x\)
\[
\begin{aligned}
 h_b&=H_0+\Delta H_1+\Delta^2 b/2,&
 l_b&=l_0+\Delta l_1+3\Delta^2 h_b,& p_b&=l_1+6\Delta h_b,\\
 f_b&=10b+l_bw_1(x)+3p_bw(x),&
 c_b&=M_{02}(\theta x) f_b,&
 \mathcal B(b)&=b_0+\Delta(\bar G(x)c_b+w(x)h_b).
\end{aligned}
\]
For \(b\) the greater of \(b_0\) and the true supremum of
\(|B_1|\) on the cell, these bound the full interval from zero
through the cell, because the envelopes are nondecreasing.
In particular \(b\le\mathcal B(b)\). The map is affine, with slope
checked below one. Round its fixed point up, then use
\(h_b,H_1+\Delta b,b,l_b,p_b\) for the next cell. All rounding in
the checker is upwards with denominator \(10^9\), or exact.

Let \(J\) be the step function whose value on this cell is
\[
 J(x)=\frac{p_b}{x}\left(\frac{f_b}{2(1-\theta x)}+3c_b\right).
\]
Then \(|LC'+3L'C|(t)\le t J(x)\) throughout the cell. Indeed
\[
 LC'+3L'C=-(L/Q)(10B_1+LW'+3L'W)+3(L'-qL/Q)C .
\]
The bound \(0\le tq(t)/Q(t)\le2\) gives
\(|L'-qL/Q|(t)\le6\int_0^t|H(u)|du\). Replace \(|H|\) by the
nondecreasing step bound \(h_b\). Its accumulated integral times
six is convex and equals \(p_b\) at \(x\), hence is at most
\(t p_b/x\) for \(t\le x\). One more integration gives
\(|L(t)|\le t^2p_b/(2x)\). The checker verifies that \(J\)
is nondecreasing.

**Backward adjoint bounds.** Write \(U_*=\sup_{[0,h]}|z_Y|\),
\(V_*=\int_0^h |v|\). From (3), changing integration order,
\[
\begin{aligned}
 V_*&\le h(1-\theta h)M_{02}(\theta h)|v(h)|+
        U_* \int_0^h \bar G(x)M_{02}(\theta x)\,dx,\\
 \int_0^h |v| xJ(x)\,dx
  &\le h^2 J(h)(1-\theta h)M_{12}(\theta h)|v(h)|+
        U_*\int_0^h\bar G(x)xJ(x)M_{12}(\theta x)\,dx .
\end{aligned}
\]
For (4) bound the absolute initial values of \(z_p,z_G,z_q,z_Q\)
by
\[
 \begin{aligned}
 P_*&=d\sqrt{1+4(1-g_-)^2},&
 G_*&=\sqrt{4/g_-^2+(2-4g_-)^2+4},\\
 q_*&=\max(p_+,p_-)P_*+2s_*,&
 Q_*&=\max(p_+,p_-)G_*+s_* P_*+10s_*g_+/3+2q_* .
 \end{aligned}
\]
Here \(|\eta\cdot e|\le d\) by tangency and
\(|2-8g+8g^2-2P|\le2\). Integrating (2) successively gives
\[
 U_*\le1+hP_*+h^2G_*/2+h^3q_*+h^4 Q_*/4+
 \frac{h^3w(h)}6U_*+
 \left(10+3h^3w(h)+h^4w_1(h)/4\right)V_* .
\]
The checker substitutes the first bound on \(V_*\), checks that
the coefficient of \(U_*\) is below one and solves for \(U_*\)
as an affine upper bound in \(|v(h)|\). Insert this in (5) using
\[
 |A_0|\le(1/2+\sqrt2\,g_+^2)d^2+2g_+d,\qquad
 \int_0^h|HC|\le\sum\Delta h_b c_b.
\]
All integrals on the right sides of the adjoint bounds use right
endpoint sums of increasing majorants. This proves (1).

## 4. A test involving only forward transport on a finite interval

Use a late cut \(b>h\) satisfying the [entry test](bend_tail.md#1-variables-and-entry-test)
at \(T=t(b)\). Let \(P_f(b,x)\) be the first-variation propagator
of \(a'=f(a)\). The following vectors use the map \(\Psi\) of §1,
with all its derivatives at \(b\):
\[
\begin{aligned}
 A_i &=D\Psi\,\partial_{y_i}a(b),\qquad U_b=D\Psi\,u(b),\\
 V_b &= D\Psi\,P_f(b,h)e_W/Q(h),\\
 C_b &=D^2\Psi[u(b),u(b)]+
          D\Psi\int_h^b P_f(b,x)D^2f[u(x),u(x)]\,dx .
\end{aligned}
\]
Here \(e_W\) is the coordinate unit vector in the \(W\) slot.
The integrand before propagation has only two nonzero slots,
\(2HC\) in \(Y\) and \(-2(LC'+3L'C)/Q\) in \(W\).
All dynamical data in these formulas use first variations only.
The second differentials of explicit functions are evaluated
algebraically. For the tail tangent budget in (6)–(9) of
[the tail estimate](bend_tail.md), use \(U_b\) at fixed reset time
\(T\), including its equilibrium variation.

For \(V=(N,Z,H,\dot N,\dot Z,\dot H,V_K)\) in integral coordinates put
\[
 \mathcal A(V)=(\dot Z+6\dot E H,-Z/T,\dot N,-N/T,
       -6(R\dot H+\dot E N),6RH/T,-V_K).
\]
Then \(\mathcal D_T(V)=\lambda\cdot\mathcal A(V)\) with
\(\lambda=(M,T\dot M,\ell,T\dot\ell,n,T\dot n,I_{>T})\).
Take the box with center \((1,0,\dots,0)\) and radii from
(8) and the \(I\) bound in (9) in the tail estimate. Write
\(\mathcal A_y\) for the matrix with columns \(\mathcal A(A_i)\).
Thus
\[
 \mathcal A_y^t\lambda=\Lambda\eta,\qquad
 \lambda\cdot\mathcal A(V_b)=\Lambda v(h).
\]
The exact signed identity for the remaining term of (5) is
\[
 \Lambda k_{(h,\infty)}=
  \lambda\cdot\left[-\mathcal A(C_b)+
             12(U_b)_R (U_b)_{\dot E}\,e_5\right]+B_{>T},        \tag{7}
\]
where \(e_5\) selects \(n\), the fifth entry counting from one.
Indeed at the reset cut the geodesic's second variation is
\(D\Psi P_f(b,h)a_2(h)+C_b\). Apply the second concomitant identity
from [the integral proof](contact_integral.md#3-eliminating-the-second-shooting-variation)
on \([T,\infty)\). Its terminal value is zero for the stable
family. Integration by parts contributes the lower endpoint
\(-12 n(T)(U_b)_R(U_b)_{\dot E}\) before solving for the initial
concomitant. This gives the plus sign in (7).

**A division-free sufficient bound.** Fix a desired signed upper
bound \(m_*>A\), with \(A,B\) from (1). For each sign separately,
choose any three-vector \(r\) satisfying \(\eta\cdot r\le1\).
It suffices that for both signs
\[
 \operatorname{supp}\left(
 -\mathcal A(C_b)+12(U_b)_R(U_b)_{\dot E}e_5
 \ \pm B\mathcal A(V_b)-(m_*-A)\mathcal A_y r
 \right)+E_B\le0,                                               \tag{8}
\]
where \(\operatorname{supp}(p)=p_1+\sum_i \mathrm{radius}_i |p_i|\)
maximizes the linear functional over the stated box and \(E_B\)
is (9) in the tail estimate. Indeed using the true \(\lambda\)
and maximizing over the two signs bounds the numerator of
\(k_{(h,\infty)}+B|v(h)|\) by \((m_*-A)\Lambda\). The positive
denominator cancels. One may take \(r=e/d\) since \(\eta\cdot e\le d\).
Any multiple of \(\xi\) can be added to \(r\) because of tangency.
This freedom can reduce interval errors when applied before taking
the support. For an absolute bound test both signs of the entire
first two terms as well.

The numerical values in (1) are proved. The finite tests (8)
have **not** been established throughout the required region.
In particular there is no uniform estimate here on the nonlinear
forcing transported from \(h\) to \(b\). Also (8) permits slack
from (1), even with exact data at arbitrarily late cuts.

The checker provides `transfer_vector` for \(\mathcal A\) and
`support_residual` for (8). Supply the [tail budget](bend_tail.py),
the center \(p\) of the entire vector inside the support for one
choice of sign, and optionally its componentwise error radii
\(\delta\). The checker adds \(\delta_1+\sum_i\mathrm{radius}_i\delta_i\)
to cover these errors. On the projected direction with \(\mu>0\),
\(\eta=(e+d_0\xi)/\mu\) where \(d_0=-e\cdot\xi\). The two-dimensional
freedom \(r=\eta+\tau,\ \eta\cdot\tau=0\) is then available directly.

## 5. A uniform check on the homogeneous family

The integral method gives a bound for **every** unit tangent at
a constant shot, throughout \(1/3<m<1/2\):
\[
                        -11/4<k<9/10.                          \tag{9}
\]
This checks the signs and size of the separate terms. The constant
shots are outside [the witness region](bend_normal.md), since
\(K\le K_e\) at a constant shot requires
\(g=m\ge(1+(81/1024)^2)/3>.3335\).

Put \(L_0=2(1-m)\), \(g=m,\ P=mL_0,\ D=P(1-2m)\).
In the [integral coordinate](contact_integral.md#1-a-coordinate-for-the-angular-energy),
\(R=t+(3m-1)L_0 t^2\), \(U,E\) are constant and
\((M,\ell,n)=(1,0,0)\). Use the local stable surface through the
[constant shot](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).
The terminal first variation there is \(\delta\dot U(0)\) since
\(\ddot U=-3\dot E^2\). Its oriented covector is
\[
 \nabla_y\pi=(L_0(4m-1),2,2/m),\qquad
 \pi=P^2/g^2+(6-4/g)P+2D/g.
\]
It is nonzero and positive on \(X\), so the local stable equation
is regular. Write any tangent as
\(\xi=(x,p,-mp-m(1-m)(4m-1)x)\), and use \(H=\delta E,\ Z=\delta U\)
in this section only. The first variation gives \(Z=x+p/P\)
constant. The linearized \(E\) equation is
\[
 \frac{d}{dt}(R\dot H)+\lambda H=L_0^2 Z,\qquad
 \lambda=L_0(6-8m),\qquad H(0)=x/2 .
\]
With \(\phi=H-L_0^2 Z/\lambda\),
\[
 \frac{d}{dt}(R\dot\phi^2+\lambda\phi^2)
      =-\dot R\dot\phi^2,\qquad
 0\le 6\int_0^\infty\dot H^2\,dt
 \le J=6\lambda(x/2-L_0^2 Z/\lambda)^2
\]
because \(\dot R\ge1\) and \(R(0)=0\). The curvature formula reduces to
\[
 |\nabla_y\pi|\,\mathrm{II}(\xi,\xi)
        =6\int_0^\infty\dot H^2\,dt-Q_0,\quad
 Q_0=\nabla_y^2\pi[\xi,\xi].
\]
Equivalently differentiate \(\pi=3\int\dot E^2\,dt\) twice on a
stable curve, using the local stable decay from
[the integral proof](contact_integral.md#3-eliminating-the-second-shooting-variation).
This argument does not divide by \(\dot U\).

Both quadratic forms
\[
  \frac{11}{2m}|\xi|^2-Q_0,\qquad
  \frac{9}{5m}|\xi|^2+Q_0-J
\]
are positive definite in \((x,p)\). The checker substitutes
\(m=(2+3r)/(6+6r)\), \(r>0\), and verifies strictly positive
coefficients in each numerator and denominator of the \(pp\)
entry and determinant of both matrices. Since
\(|\nabla_y\pi|\ge2/m\), this proves (9).

## Replay

Use Python 3.9+ and SymPy from the problem root.

~~~sh
python3 -B research/detached/general/bend_radial.py
~~~

The exact arithmetic checks cover the coordinate identities, the
axis contributions and the bounds of (1) and (9). They do not
integrate a family of regular stable trajectories. All arguments
in this note are outside Lean.
