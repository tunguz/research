# A larger analytic chart and capture at order five

Use the [order-five variables](FIVE_PATH.md) and the projected
equations of [the phase chart](PHASE_CHART.md#1-variables-and-projected-equations).
The angular output is \(\Gamma=\log(K/K_5)/b^2=\kappa/b\).
Here \(l=8,\ \lambda=72,\ b=5/104,\ m=(1-b)/3,\ \alpha=2(1-m)\)
and \(\beta=2(1-2m)\). Write \(\rho^2=|s|^2+|Z|^2\).

**Chart.** The holomorphic branch through the order-five seed extends
to \(\rho<R=.045\) with \(|\Gamma|<120R^2\). On the common parameter
ball it agrees with the [earlier chart](FIVE_PATH.md), since both
continue the same analytic germ.

**Capture.** Suppose a regular profile of order five, including
possible affine resonances, satisfies
\[
 K\ge K_5 e^{-b^2 r},\qquad 0<r\le10^{-5},\qquad
 \sigma^2=\langle G/m-1\rangle_x/b+r\le .040^2,\qquad
 \rho\le.037.
\]
Then it belongs to this chart. This assertion assumes no connectedness
of the order space. Confinement to the two indicated size bounds is
proved by [the resonant Jacobi comparison](FIVE_JACOBI.md).

## 1. The bounds for one iteration

We use \(X=-\cos\theta,\ d=1-X^2,\ t=dx/dX,\ g=t_\theta/t\),
\(h=1-\delta,\ H=bh\) and \(w=4\sqrt d/\pi\).
Means and norms use \(dX/2\), with subscript \(x\) indicating \(dx/2\).
Write \(e=G/m-1,\ f=\log(1+e),\ u=\log(G^2P/(m^3\alpha))\),
\(k=\log(K/K_5),\ v=u-3f,\ j=3f-2u+k\). Thus
\(F=f/b,\ U=u/b,\ v_s=v/b,\ j_s=j/b,\ \kappa=k/b\).
Let \(p=\sqrt3 X,\ \eta=\sqrt{17}P_8(X)\), giving
\(s=\langle p F\rangle,\ Z=\langle\eta F\rangle\).
Use the [five updates](PHASE_CHART.md#one-iteration) unchanged.
In particular \(a=((1-b)(\exp(bF)-1)/b-\delta)/h\),
and the scaled sources \(N,B,D,J\) are those of
[(8) in the finite proof](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball).

Every number in this table multiplies \(R\), even in the last
column. The first column of numbers defines the open complex
ball for the iteration. The last column gives the initial
bounds for an actual competitor in §3. The potential row is a
derived estimate used in the eigenvalue step. All other rows are
norms of linear expressions in the input variables of the iteration.

| Quantity | Symbol | Chart | Real start |
|---|---|---:|---:|
| \(\|F\|_2\) | \(F_2\) | 1.3 | 1.65 |
| \(\|F_\theta\|_2/l\) | \(F_a\) | 1.2 | 2.4 |
| \(\|F\|_\infty/\sqrt l\) | \(F_m\) | 3.1 | 145 |
| \(\|U\|_2\) | \(U_2\) | 3 | 7.7 |
| \(\|U\|_\infty/\sqrt l\) | \(U_m\) | 3.35 | 28 |
| \(\|\sqrt d\,U_\theta\|_\infty\) | \(U_z\) | 10 | 19 |
| \(\|v_s\|_2,\ \|j_s\|_2\) | \(v_2,j_2\) | 3.5, 4 | 4.2, 9.2 |
| \(\|g\|_\infty,\ \|g/\sqrt d\|_2\) | \(g_m,g_d\) | 1.2, .86 | 2, 1.5 |
| \(|\kappa|\) | \(\kappa_m\) | .26 | .015 |
| \(\|V\|_2\) | \(V_*\) | 8.6 | 12 |
| \(|\delta|\) | \(\Delta\) | .25 | .96 |
| \(\|v_s\|_\infty/\sqrt l,\ \|j_s\|_\infty/\sqrt l\) | \(v_m,j_m\) | 7.8, 8.7 | 480, 480 |
| \(\|g\|_2\) | \(g_2\) | .76 | 1.25 |
| \(\|U_\theta\|_2\) | \(U_a\) | 7.3 | 26 |
| \(|\langle F\rangle|\) | \(C_m\) | .5 | 1.65 |

Set \(h_*=(1-\Delta R)^{-1}\),
\(M=b\sqrt l R\max(F_m,v_m,j_m)\) and \(e_*=(1-M/3)^{-1}\).
Thus \(|R_s(y)|=|\exp(by)-1-by|/b^2\le e_*|y|^2/2\)
for any of the three arguments. In particular
\[
 \|a\|_2/R\le a_*=
 h_*\left[\sqrt{(1-b)^2 F_2^2+\Delta^2+2(1-b)C_m\Delta}
       +(1-b)e_* b F_2 F_m\sqrt l R/2\right],
\]
by expanding the squared norm of the linear part
\((1-b)F-\delta\) before estimating the remainder.
The projected first-order inverse takes
\(a-g^2\) of norm at most \((a_*+g_mg_2R)R\)
to \(g^+\) with factors \(\sqrt{2/3},1/\sqrt3,1/2\)
for the sup, divided and ordinary \(L^2\) norms respectively.
The [two-ended estimates](FINITE_EVEN.md#5-controlling-the-final-diagonal)
give the first two. For the third use
\[
 \|y_\theta+2y\cot\theta\|_2^2-
 \|y_\theta-2y\cot\theta\|_2^2=4\|y\|_2^2
\]
by integration by parts for regular smooth data, then density.
The normalizing exponential for \(t\) is well defined since
\(\pi g_m R<.3\). As in the finite proof, integrating its derivative
and using the degree-one gap yields
\(t_m=(1-\pi g_mR)^{-1}\) for \(\|t\|_\infty\)
and \(t_d=g_2 t_m/\sqrt2\) for \(\|t-1\|_2/R\).

For the complex chart the [potential contraction](PHASE_CHART.md#3-a-holomorphic-ball-with-an-explicit-radius)
gives \(\|V\|_2/R\le35a_*/6+35g_m g_2R/4<V_*\).
The same [order-five spectral constants](FIVE_PATH.md#1-a-small-holomorphic-chart)
\(K'_5<1.326,\ S<.75\) suffice. On the shift contour
\(|\tau|=2l(1-\nu)\), all complementary absolute gaps are
at least \(\nu\) times their unshifted size. Hence, using
\(\nu=.95\), the [eigenvalue argument](PHASE_CHART.md#2-the-simple-eigenvalue)
gives a simple root with
\[
 \tau_*=\frac{1.326 V_*}{1-.75 V_* R/\nu},\qquad
 |\tau|<\tau_* R<2l(1-\nu),\qquad
 |\delta^+|/R\le\frac{\tau_*}{\lambda-8/3-\tau_* R}.
\]
All denominators here are positive.

In units of \(R^2\), bound
\(\|N\|_2/\sqrt l,\ \|D\|_1,\ \|D\|_2/\sqrt l,\ \|J\|_2/l\)
respectively by
\[
 \begin{aligned}
 N_2&=e_*[(2/3)F_2F_m+\alpha v_2v_m]/2,\\
 B_1&=h_*[2\Delta U_2+e_*(2F_2^2+\alpha v_2^2+\beta j_2^2)/2]+g_2U_a,\\
 B_2&=h_*[2\Delta U_2/\sqrt l+e_*(2F_2F_m+\alpha v_2v_m+\beta j_2j_m)/2]
         +g_dU_z/\sqrt l,\\
 J_2&=h_*[N_2/\sqrt l+\lambda\Delta F_2/l]+g_m F_a .
 \end{aligned}
\]
The two products involving derivatives use Cauchy–Schwarz or
the sup bound in the table. In particular \(g_2U_a\) in \(B_1\)
avoids the larger cost of a uniform bound on the flux.

## 2. Simultaneous estimates for the four complementary inverses

Write \(\mu_i=i(i+1),\ r_0=\alpha/[b(\lambda-2)]\),
\(r_*=r_0h_*\). On degrees \(i\ge2,\ i\ne l\), consider the
following multipliers, all zero elsewhere,
\[
 R_i=\frac1{\lambda-\mu_i},\qquad
 T_i=\frac{(\lambda-2)R_i}{\mu_i-2},\qquad
 A_{q,i}=3r_0 T_i-\frac{q}{\mu_i-2}\quad(q=1,2).
\]
Use the same letters without the index for the operators, writing
\(R_l^{\rm inv}\) for the first to distinguish it from the radius.
The bounds on the norms \(L^1\to L^2,\ L^2\to L^\infty\)
are respectively \(1.2/\sqrt l,.852,.559,.671\) for the four
operators. Indeed for each multiplier \(a_i\) both norms are at most
\((\sum_i(2i+1)a_i^2)^{1/2}\) by Legendre orthogonality and
\(|P_i|\le1\). Sum through \(N=160\), then use \(2/i^2,140/i^4,3/i^2,3/i^2\),
\(2i+1\le3i\) and the integral test. The derivative bounds
\(\sup\sqrt{\mu_i}|R_i|<.55,\ \sup\sqrt{\mu_i}|T_i|<.65\)
follow by the same split, and \(|R_i|\le1/(2l)\).
The inverse \(D_2^{-1}\) of \(\mathcal D-2\) off degrees 0,1
has the [bound .674](NINE_PEAK.md#1-a-holomorphic-chart-with-radius-030)
and derivative bound .62.

The equations give \(U_\perp^+=D_2^{-1}D\) and
\(F_\perp^+=(r_0/h)TD+R_l^{\rm inv}J\).
Thus in units of \(R^2\) the three rows for each complementary
output have factors
\[
 \begin{aligned}
 u_2&=.674B_1,& u_m&=.674 B_2,& u_z&=2u_2+3.5B_1,\\
 f_2&=.852r_*B_1+J_2/2,& f_m&=.852r_*B_2+1.2J_2,&
 f_a&=.65r_* B_2/\sqrt l+.55J_2 .
 \end{aligned}
\]
Here the \(u_z\) estimate is the
[integrated flux bound](PHASE_CHART.md#3-a-holomorphic-ball-with-an-explicit-radius).
Let \(r_p\) denote the upper bound on \(\rho\), equal to \(R\)
for the complex chart. Write \(y=r_p/R\), \(e_0=b\lambda/\alpha\).
In units of \(R^2\) use
\[
 \begin{aligned}
 c_f={}&\frac{3r_p}{l^2\sqrt{2l+1}\,R^2}
   +\frac{\Delta/R+(1+\Delta R)1.28 g_2^2}{1-b}
   +.29 f_2+1.28 e_* b F_2^2/2,\\
 u_e={}&\frac b\alpha
     [e_*((2/3)F_2^2+\alpha v_2^2)+(1+\Delta R)g_m F_a l] .
 \end{aligned}
\]
These bound the mean of \(F^+\) and the \(L^2\) error in degrees
0,1 of \(U^+\) as in [the finite proof](ODD_EXTEND.md#strict-inclusion).
In the latter, \(\|\Pi_{01}N\|_2\le2\|N\|_1\) by joint evaluation,
while \(\|\Pi_{01}(gF_\theta)\|_2\le\|g\|_\infty\|F_\theta\|_2\).
The tilt coefficient in \(U^+\) is \(\xi s\) before this error,
where \(\xi=b(\lambda-2+2\delta)/\alpha\) has \(|\xi|< e_0\).
Consequently the bounds for the \(F_2,F_a,F_m,U_2,U_m,U_z,U_a,C_m\)
rows after dividing by \(R\) are
\[
 \begin{gathered}
 \sqrt{y^2+(c_f^2+f_2^2)R^2},\quad
 \sqrt{(1+1/l)y^2+f_a^2 R^2},\quad
 \sqrt{2+4/l}\,y+(c_f/\sqrt l+f_m)R,\\
 \sqrt{e_0^2 y^2+(e_0^2c_f^2+u_2^2)R^2}+u_eR,\quad
 [\sqrt3 e_0 y+(e_0c_f+2u_e)R]/\sqrt l+u_m R,\quad
 \sqrt3(e_0 y+u_eR)+u_zR,\\
 \sqrt2(e_0 y+u_eR)+.62B_2\sqrt l R,\qquad c_fR .
 \end{gathered}
\]
This uses orthogonality also for the angular derivatives.

For \(3F^+-qU^+\) control the shared source \(D\) directly
on degrees \(i\ge2,\ i\ne l\). The multiplier is
\(A_{q,i}+3r_0\delta T_i/h\), so use
\[
 \begin{aligned}
 M_q&=m_q+3r_0\Delta R h_*\cdot.852,\qquad (m_1,m_2)=(.559,.671),\\
 P_q&=M_qB_1+1.5J_2,\qquad P'_q=M_qB_2+3\cdot1.2J_2,\\
 u_l&=\min(\sqrt{2l+1}B_1,\sqrt l B_2)/(\lambda-2).
 \end{aligned}
\]
The factors \(P_q,P'_q\) multiply \(R^2\) for the \(L^2\)
and scaled sup norms on those degrees. The degree \(l\) coefficient
of \(U^+\) costs at most \(u_l R^2\) **separately**, since the
corresponding degree of \(F^+\) is \(Z\eta\).
Set \(z_q=|3-qb(\lambda-2)/\alpha|+2qb\Delta R/\alpha<3\).
Orthogonality in \(L^2\) and joint evaluation on \(p,\eta\)
give the two bounds below for \(3F^+-qU^+\), divided by \(R\),
\[
 \begin{aligned}
 &\sqrt{9y^2+((3-qe_0)c_f R)^2+(P_q R)^2}+q(u_e+u_l)R,\\
 &\sqrt{9(2+1/l)+3z_q^2/l}\,y+
    (|3-qe_0|c_f+2q u_e+q u_l\sqrt{2l+1})R/\sqrt l+P'_qR .
 \end{aligned}
\]
The second row includes division by \(\sqrt l\).
For \(q=2\) add \(\kappa_m,\kappa_m/\sqrt l\) respectively to
bound \(j_s^+\). This is justified by the independent scalar bound.
Indeed with \(F^+\) already strictly within its rows,
\[
 |\Gamma^+|/R^2\le 7.51(c_f+t_dF_2+t_m e_* b F_2^2/2)
                 +t_m e_*(3F_2^2+2v_2^2+j_2^2)/2 <120
\]
by [the mean update](ODD_EXTEND.md#strict-inclusion), also giving
\(|\kappa^+|<\kappa_m R\).

The [rational verifier](five_enlarged.py) checks all these strict
inequalities. Take the maximum of the indicated normalized norms.
In particular \(\|U_\theta\|_2\) may be included by taking the
intersection with that weak derivative space, which is complete
by testing against functions on the interior. The inverse bounds
above give a holomorphic map into this intersection. Strict inclusion
therefore gives the unique analytic fixed point by the
[disk-metric proof](PHASE_CHART.md#existence-uniqueness-and-analytic-dependence).

To check the germ, use the two parameters
\(\zeta=G_x(0)/(1-3G(0)),\ \epsilon=G'''(-1)/G(-1)\)
of the [local bifurcating family](BIFURCATION.md#3-existence-regularity-and-local-uniqueness).
Its data vary smoothly in every fixed \(C^j\) norm, also after
the phase change. Indeed near the left end \(\theta/\sqrt{1+x}\)
is a smooth positive factor by substituting
\(-1+(1+x)y^2\) in the length integral. Consequently
\((1+X)/(1+x)\) extends smoothly and positively. The other end
uses \(\pi-\theta\), and the inverse phase map is regular as well.
In particular \(g/\sqrt d=t_X/t\) and
\(U_\theta=\sqrt d\,U_X\) tend uniformly to zero at the seed.
There \(x=X\) and the phase change contributes nothing to the
first variation of the constant \(G\). On the affine curve,
\(\partial_\zeta s=1/(\sqrt3 m)\) and \(\partial_\zeta Z=0\).
The third derivative of \(\partial_\epsilon G\) is a nonzero
multiple of the degree-five Jacobi polynomial. Therefore
\(\partial_\epsilon F\) has exact degree eight, so
\(\partial_\epsilon Z\ne0\).

The real inverse function theorem now supplies an open neighborhood
of \((s,Z)=(0,0)\) on which these profiles are the unique fixed
points by the same index test as in §4. Every omitted equation,
including the additional differential identity in
[the phase proof](PHASE_CHART.md#4-why-this-chart-describes-genuine-solutions),
is holomorphic after testing in the interior. Vanishing on this
real neighborhood forces every complex Taylor coefficient to vanish,
and hence the residuals vanish on the connected complex ball.
The same reasoning identifies the earlier chart on the whole
overlap. The endpoint argument in that proof gives genuine regular
profiles for all real parameters in this ball.

## 3. Initial estimates for real candidates

Set \(s_0=.040,\ t_0=.925,\ T=\langle e\rangle_x=b(\sigma^2-r)\),
\(\varepsilon=b^2r\). The [shifted mean estimates](ODD_EXTEND.md#1-bounds-on-all-competitors)
apply with \(2.31<c_b=(4b+5)/((2+b)(1+2b))<2.313\),
\(\sigma^2>.85r,\ |T|\le b\sigma^2\). In detail, writing
\(R_u(y)=\exp y-1-y\), \(S=3R_u(f)+2R_u(v)+R_u(j)\)
in this paragraph, the identity \(\langle S\rangle_x+k=3bc_b T\)
and \(k\ge-\varepsilon\) give the lower bound on \(\sigma^2\).
The integrated estimates therefore yield
\[
 \begin{aligned}
 |k|,\ \langle S\rangle_x &\le7.5b^2\sigma^2,\qquad
 \|f\|_{2,x}^2\le\langle e^2/(1+e)\rangle_x\le2.5b^2\sigma^2,\\
 \langle|e|\rangle_x&\le1.6 b\sigma,\qquad
 (\|v\|_{2,x},\|j\|_{2,x},\|u\|_{2,x})\le(4,8.8,7.3)b\sigma,\\
 \langle N_f\rangle_x,\quad\langle Q(1+e) f_x^2\rangle_x
     &\le5.13b^2\sigma^2,\qquad
 \langle|D_u|\rangle_x,\quad b^2\langle B\rangle_x\le6b^2\sigma^2 .
 \end{aligned}
\]
Here \(N_f=b^2 N,\ D_u=b^2 B+\beta k\).
For the absolute mean of \(e\) use \(1+T\le1+bs_0^2\).
For the three logarithms use the positive parts argument with
\(\varepsilon/(b\sigma)<.0002\). The first flux uses
\(2.5(2+b)<5.13\) and the second uses
\(\langle D_u\rangle_x\le(6-4m/\alpha)bT\),
\(D_u\ge-\beta\varepsilon\), and \(2\beta<6-4m/\alpha\).
All these estimates precede any pointwise bound on \(G^2P\).

Use the [Green and phase bounds](FIVE_PATH.md#2-capture-using-only-a-small-mean)
with \(s_0+\sqrt{10(1/12+.4bs_0)}<.96\). We get
\[
 |Q/(b(1-x^2))-1|,\ |\delta|,\ |ht-1|\le.96\sigma,\qquad
 Q/(b(1-x^2)),h>.96,\quad t_0<t<1/t_0.
\]
Write \(M=\max(\|f\|_\infty,\|v\|_\infty,\|j\|_\infty)\).
The [endpoint integration estimate](ELEVEN_CAPTURE.md#2-uniform-control-of-the-exponential-remainders)
applied to the two fluxes gives a nonlinear part no greater than
\[
 \frac{12b\sigma^2}{.96}
 \left(1+\log\frac{2}{b^2\sigma^2}+M\right)<(.37+.025M)\sigma ,
\]
since \(2/(bs_0)^2<\exp(14)\) and the bound divided by
\(\sigma\) increases up to \(s_0\). For the linear terms use
\(2\sqrt2/(.96b)\) times
\(((2/3)1.59+4\alpha)b\sigma,\ 14.6 b^2\sigma\), respectively.
Including the means gives
\[
 \|f\|_\infty\le(20+.025M)\sigma,\quad
 \|u\|_\infty\le(2.8+.025M)\sigma,\qquad
 M\le(66+.125M)\sigma .
\]
Thus \(M<2.7,\ \|f\|_\infty<.81,\ \|u\|_\infty<.12\),
\(1+e>.4,\ \exp(u)<1.17\).

The [weighted mean-square test](ELEVEN_BOUND.md#1-mean-and-length-bounds-at-this-degree)
now applies at \(a=1.17,\ c=1.13\). Indeed
\(c(c^2-a)^2>3a^2(a-c)(c-1)^2,\ 4c^2>3a^2\).
In that argument the mean of \(S_0\) is bounded by
\(3bc_bT+6\varepsilon\le3c_b b^2\sigma^2\), since
\(\langle\exp j\rangle_x=1-4mT/\beta<3\).
Consequently \(\langle e^2\rangle_x\le2.65b^2\sigma^2\).

Set \(A_0=\sqrt{(1-b)^2\cdot2.65+.96^2+2\cdot.96s_0}/.96\),
\(W=A_0/t_0^{3/2}\). Then \(\|a\|_{2,x}\le A_0\sigma\).
Apply the three phase inverse bounds of §1 to \(t_\theta\)
with source \(ta\), then divide by \(t\). This gives
\[
 \|g\|_\infty,\ \|g/\sqrt d\|_2,\ \|g\|_2
   \le(\sqrt{2/3},1/\sqrt3,1/2) W\sigma .
\]
The [real Riccati inequality](EFFECTIVE_EVEN.md#the-mode)
gives \(\|V\|_2\le(35/6)A_0\sigma/\sqrt{t_0}\).
Integrating from both ends gives
\(\|Qu_x\|_\infty\le(14.6+6\sigma)b^2\sigma\).
Use \(Qu_x=b^2ht\sqrt d\,U_\theta\) and
\(\langle Q(1+e) f_x^2\rangle_x=b^3h\langle t(1+e)F_\theta^2\rangle\).
Finally integration by parts gives
\[
 b^3h\langle t U_\theta^2\rangle
 =\langle Q u_x^2\rangle_x
 \le 2b\|u\|_{2,x}^2+\|u\|_\infty\langle |D_u|\rangle_x .
\]
Together with the sup and mean bounds these imply the last column
of the table, checked by the function **initial**.

## 4. Repeated estimates for the same real profile

For an actual smooth profile, the physical eigenvalue has index
five by its node count. The calculation of §1 with \(\nu=.89\)
and \(V_*\le12\) still gives a simple root strictly within the
larger contour. Along real potential multiples from zero to the
actual one the contour stays clear. Thus this root has index
five and gives the actual shift. Once all chart bounds hold, the
smaller contour gives the same root by this argument.

Each pass uses the following real-input changes to §§1–2.

* Take \(r_p=.037\), retain the original scalar bound \(\kappa_m\),
  and cap \(M\) for the exponential estimate at 2.7 by §3.
  The row for \(a\) may also use the upper bound
  \[
   \frac{h_*}{\sqrt{t_0}}
     \sqrt{(1-b)^2\,2.65 (s_0/R)^2+\Delta^2+2\Delta s_0^2/R}
  \]
  by expanding the squared norm with \(dx/2\) and using
  \(|T|\le b\sigma^2\). For the new \(V\) row use \(35a_*/6\)
  with the smaller bound for \(a_*\).
* In units \(lR^2\) the sup bounds on \(N,B\) are
  \(N_m=e_*[(2/3)F_m^2+\alpha v_m^2]/2\),
  \(B_m=e_*[2F_m^2+\alpha v_m^2+\beta j_m^2]/2\).
  Since \(N,B\ge0\) on real profiles, §3 gives independent
  \(L^1\) bounds. Use \(\|f\|_2^2\le\|f\|_1\|f\|_\infty\)
  to take the smaller of each source estimate and the following,
  \[
   \begin{aligned}
    N_2&:\quad\sqrt{5.13 N_m/t_0}\ s_0/R,\\
    B_1&:\quad h_*[2\Delta U_2+6(s_0/R)^2/t_0]+g_2U_a,\\
    B_2&:\quad h_*[2\Delta U_2/\sqrt l+\sqrt{6B_m/t_0}\ s_0/R]
                    +g_d U_z/\sqrt l .
   \end{aligned}
  \]
* Take the minimum of the old and new factors in every row.
  Each estimate holds on the same genuine solution, since it
  already satisfies the projected equations and the correct
  eigenvalue condition. This step assumes no local uniqueness.

After five passes every bound is strictly within its chart row.
The actual solution is therefore a fixed point in the uniqueness
ball, which proves capture.

Run the [verifier](five_enlarged.py) using Python with assertions
enabled and python-flint. It checks the initial bounds, all strict
inclusions and the five passes with rational arithmetic and
outward rounding. The [replay](five_enlarged_replay.txt) records
the final row bounds in table order. The argument is outside Lean.

~~~sh
python3 -B five_enlarged.py
~~~
