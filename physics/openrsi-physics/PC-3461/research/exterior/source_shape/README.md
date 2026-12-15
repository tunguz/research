# Boundary data forced by the smooth exterior response

**Differential rotation alone fails at first order.** Even with both shifts free, a round spatial metric and constant lapse cannot accommodate the non-affine direction through any equal-spin seed. The smooth horizon solution forces a varying lapse relative to the Hopf circumference and a deformation of the spatial metric. The boundary expansion also requires logarithms. These are local, necessary tests for a proposed exterior with deformed conformal infinity.

Use the stationary, biaxial, smooth degenerate horizon hypotheses of the [linear response](../response.md), now allowing the conformal boundary to vary. Take AdS radius one and the nonrotating time $t$. Work first with the explicit linear solution in its forced angular channel. Define
$$
 s=(n+1)(n+6)/10,\quad c=1+3s,\quad e=2s^3(s+1)^2(2s+1),
 \quad \ell=n+3,\quad L=\ell(\ell+1)=6+10s.
$$
Write $\alpha=[\delta G]_\ell/(s/c)$ in the horizon normalization $\Lambda=-1$. In the orientation of the response note put
$$
 \mu=\cos\theta,\quad q=1-\mu^2,\quad P=P_\ell(\mu),\quad
 \eta=d\psi+\mu\,d\phi/2,\quad
 \Omega=d\mu^2/q+q\,d\phi^2,\quad \sigma=\Omega/4,\quad
 v=-qP'\,d\phi .
$$
Products of one-forms in metric formulas are symmetrized.

## The leading metric

In the polar gauge of the [lift](../lift.py), divide the tangential metric by $x=r^2$ at infinity. The result is $\gamma_0+\alpha g_1+O(\alpha^2)$, with
$$
 \gamma_0=-dt^2+\eta^2+\sigma,\qquad
 g_1=BP(dt^2+\eta^2)+2(J/\sqrt e)P\,dt\,\eta+KP\sigma
       +2(C\eta-(A/\sqrt e)dt)v,
$$
$$
\begin{aligned}
 B&=-\frac{3c(4s^2+5s+2)}{4s(s+1)},&
 J&=3cs(s+1)(2s+1),\\
 K&=\frac{3c(3s+2)(19s+10)}{4s(s+1)(5s+2)},&
 C&=\frac{9c(2s+1)(3s+2)(5s+6)}{16s(s+1)(5s+2)(5s+3)},\\
 A&=\frac{9cs(2s+1)(3s+2)}{8(5s+3)}.
\end{aligned}
$$
Indeed the lift uses time $\sqrt e\,t$. Its limits of $(e\delta\lambda_{11}/x,e\delta\lambda_{12}/x,\delta\lambda_{22}/x,k-d_D,a_1,a_2)$ are $(B,J,B,K,A,C)$ per unit amplitude. The negative sign in the last time contribution to $g_1$ comes from the timelike Gram entry.

To remove conformal and meridional gauge dependence write the boundary metric as
$$
 -N^2dt^2+b[d\psi+H(d\phi+Vdt)+Wdt]^2
       +E\,d\mu^2/q+Fq(d\phi+Vdt)^2 .
$$
Use the representative divided by $b$, and use $U=2H=\mu-2\alpha CqP'+O(\alpha^2)$ as the angular label. It fixes both poles and is monotone for sufficiently small amplitude. In that representative the two base coefficients relative to the round base in $U$ are
$$
 \mathcal E=\frac{4E(1-U^2)}{bq(U')^2},\qquad
 \mathcal F=\frac{4Fq}{b(1-U^2)} .
$$
With $\delta$ denoting the coefficient of $\alpha$, one obtains
$$
\begin{aligned}
 \delta(N/\sqrt b)&=-BP,&
 \delta V&=4AP'/\sqrt e,&
 \delta W&=(JP-2\mu AP')/\sqrt e,\\
 \delta\mathcal E&=(K-B-4CL)P+4\mu CP',&
 \delta\mathcal F&=(K-B)P-4\mu CP'.
\end{aligned}
$$
Here $U'=1+2\alpha CLP+O(\alpha^2)$ by the Legendre equation. In particular $\delta(g_{t\psi}/b)=JP/\sqrt e$, reproducing the earlier response. The base shear is $4CqP''$ and is nonzero in the interior as a function. Both axes remain regular.

The lapse ratio is constant in the background, so a relabeling cannot change its linear variation. A rigid rotation has no linear effect on the lapse, and constant time scaling adds only a constant. Thus the $\ell$ coefficient $-B\ne0$ excludes the rotation-only boundary in the symmetry class with fixed generators and allowed frame changes of [matching](../matching.md). Other angular channels cannot cancel that coefficient by linearity and harmonic orthogonality. This uses uniqueness only in the forced channel. The detailed quadratic formulas below assume the displayed first-order source with no further physical boundary modes.

For the [central slice](../../physics.md), $\tau$ is the coefficient of $\mu^n$ in $G'''/G$. At linear order $\tau/\alpha$ is the leading coefficient of $P_\ell'''$. Hence $\alpha=\tau/15$ or $\tau/105$ to first order for $n=0,1$ respectively. The response coefficients per $\tau$ are

| $n$ | $P$ in $g_{t\psi}/b$ | $P$ in $N/\sqrt b$ | $P'$ in $V$ |
|---:|---:|---:|---:|
| 0 | $7\sqrt{66}/75$ | $1127/1200$ | $133\sqrt{66}/2400$ |
| 1 | $13\sqrt{266}/1225$ | $5473/29400$ | $403\sqrt{266}/98000$ |

## The first logarithm

Use the original leading metric $\gamma_0+\alpha g_1$ above, before dividing by $b$. Take geodesic Fefferman–Graham (FG) radius $\rho=r_{\rm FG}^{-2}$, so
$$
 g_5=\frac{d\rho^2}{4\rho^2}+\frac{\gamma(\rho)}{\rho}.
$$
Put $h=c(5s+2)(5s+3)/(2s(s+1))$. The coefficient $H_c=[\gamma]_{\alpha\rho^2\log\rho}$ equals
$$
 h\left[T P\,dt^2+2(M/\sqrt e)P\,dt\,\eta+F_*P\eta^2
 +2((Y/\sqrt e)dt+Z\eta)v+D_*P\sigma-\tfrac14\nabla^2_\Omega P\right],
$$
$$
\begin{aligned}
 T&=s(12s+7),& M&=-6s^2(s+1)(2s+1)^2,& F_*&=(3s+2)(4s+1),\\
 Y&=3s^2(s+1)(2s+1)/2,& Z&=-c/2,& D_*&=-7s-4 .
\end{aligned}
$$
It is nonzero. A Taylor-only expansion of the conformally rescaled metric in this geodesic gauge fails already at first order.

For the derivation, $y=x-s$, $D=y^2(y+c)/x$, $dx/d\rho=-\sqrt D/\rho$ at the seed, and $\rho x\to1$. Pull back the lift by displacements $\delta x=f(x)P$, $\delta\mu=w(x)qP'$. The radial and mixed FG conditions give
$$
 2f'-(D'/D)f=d_D,\qquad w'=-f/(xD),\qquad f/x,w\to0
$$
with primes here in $x$. The logarithm in the lift is $\log(c/(y+c))=\log\rho+\mathrm{const}+O(\rho)$. Its coefficients in $f,w$ are
$$
 -h(1+(2s+1)/x)+O(x^{-2}),\qquad -h/(2x^2)+O(x^{-3}).
$$
The pullback adds $f\lambda'$ to the Gram variation and $-w/2$ to $a_2$. After division by $x$ the base variation becomes $(k-d_D+f/x)P\sigma+w\nabla^2_\Omega P/2$. All $x^{-1}$ logarithms cancel, giving the stated coefficient at $x^{-2}$.

## What is fixed at second order

Let $H_m=\gamma_0^{-1}H_c$ and $Z_2=\gamma_0^{-1}[\gamma]_{\alpha^2\rho^4\log^2\rho}$. Subscripts denote series coefficients without factorials. The [radial Einstein equations](../nonlinear/branches/degree4/boundary.md) for $\mathcal A=\gamma^{-1}\partial_\rho\gamma$ are
$$
 (\operatorname{tr}\mathcal A)'=-\tfrac12\operatorname{tr}(\mathcal A^2),\qquad
 2\rho\mathcal A'-2\mathcal A=\operatorname{Ric}(\gamma)^\sharp+
      (\operatorname{tr}\mathcal A)(I-\rho\mathcal A).
$$
At order $\rho^2\log\rho$ the covariant log coefficient is trace-free with respect to the full leading metric. Consequently
$$
 \operatorname{tr}\big(\gamma_0^{-1}[\gamma]_{\alpha^2\rho^2\log\rho}\big)
 =\operatorname{tr}(\gamma_0^{-1}g_1 H_m).
$$
In the usual FG power-log expansion, the first squared logarithm is possible at $\rho^4$. Indeed the trace equation fixes the trace at orders two and three, the trace-free indicial coefficient is $2j(j-2)$ at order $j$, the resonance at two is simple, and products of the first logs only drive order four onward. The $\alpha^2\rho^3\log^2\rho$ coefficient of $\mathcal A$ is $V_*=4Z_2-2H_m^2$. The two equations give
$$
 3\operatorname{tr}V_*=-2\operatorname{tr}(H_m^2),\qquad
 4V_*=(\operatorname{tr}V_*)I,\qquad
 \boxed{Z_2=\tfrac12H_m^2-\tfrac1{24}\operatorname{tr}(H_m^2)I}.
$$
The intrinsic Ricci tensor first contributes squared logarithms at $\rho^4$, and $\operatorname{tr}H_m=0$ eliminates the candidate product at $\rho^3$ on the right.

In this Lorentzian signature positivity takes a check. Direct contraction gives
$$
 \frac{\operatorname{tr}(H_m^2)}{h^2}=
 2(s+1)(5s+3)P^2+(3s+2)q(P')^2+
 |(\nabla^2_\Omega P)^{\rm TF}|^2_\Omega >0 .
$$
$P$ and $P'$ have no common interior zero and $P(\pm1)\ne0$. The round mean uses $\langle P^2\rangle=1/(2\ell+1)$ and the integrated unit-sphere Hessian identity $\langle|\nabla^2 P|^2\rangle=L(L-1)\langle P^2\rangle$, obtained by integrating by parts and commuting derivatives. Thus
$$
 \left\langle\operatorname{tr}Z_2\right\rangle=
 \frac{2h^2(5s+3)(9s+5)}{3(2n+7)} .
$$
Per $\tau^2$ the means are $455/9$ and $371800/64827$ at $n=0,1$. In this representative no adjustment of the second-order boundary metric or normalizable data can set this coefficient to zero. These constraints are independent of the global radial matching problem. They do not construct a nonlinear exterior.

## Reproduction

Run [source_check.py](source_check.py) and [fg_check.py](fg_check.py) with Python and SymPy, assertions enabled. The former verifies all-order rational identities against the lifted solution. The latter independently recovers $H_c$ from the leading boundary metric by computing the intrinsic Ricci tensor through terms linear in both $\rho$ and $\alpha$ at $n=0,1$, then integrates the squared contraction exactly. With $R=\operatorname{Ric}(\gamma)^\sharp$ the identities used there are
$$
 \mathcal A_0=-R_0/2+(\operatorname{tr}R_0)I/12,\qquad
 4\gamma(0)^{-1}[\gamma]_{\rho^2\log\rho}=
 (\partial_\rho R)_0-\tfrac12\operatorname{tr}(\mathcal A_0^2)I
 -(\operatorname{tr}\mathcal A_0)\mathcal A_0 .
$$
Both follow by expanding the two radial equations through order $\rho$.

