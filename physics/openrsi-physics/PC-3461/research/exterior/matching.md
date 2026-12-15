# Stationary matching from a homogeneous Kerr seed

This note derives necessary equations and endpoint conditions for the [exact boundary response calculation](response.md). The test is **linear** on the *full* extremal equal-spin Kerr–AdS₅ exterior, including the region away from the throat. The perturbation of interest is stationary and biaxial. It changes the extremal horizon data toward the [non-affine family](../../BIFURCATION.md). The modes in the [radiative reconstruction](../reconstruction/README.md) address a different question.

## Hypotheses and scope

Consider a stationary, biaxial solution of the linearized vacuum Einstein equations on the extremal equal-spin exterior, with the following properties.

* The perturbation admits a smooth ingoing collar, in a gauge keeping the horizon at a fixed radial coordinate. The horizon remains a degenerate Killing horizon to first order. We allow the horizon generator and the two angular velocities to vary by constants.
* The torus is fixed in primitive angles. The standard global AdS conformal boundary is fixed up to boundary isometries, stationary rigid frame changes and conformal representative. We assume the usual smooth asymptotically global AdS expansion in a nonrotating frame. It is enough to have the estimates in §5.
* We work on the exterior with spherical cover, and take the variation of the near-horizon data in a regular normalization. For a differentiable family this requires differentiability in charts controlling both the horizon and the conformal infinity. Smoothness in the radial variable at the horizon is important.

No enhanced symmetry is imposed on the perturbation. A full family satisfying these hypotheses and with nonzero first-order non-affine amplitude must supply this perturbation. The test does not handle a singular limit, a family with zero such derivative, or exteriors disconnected from homogeneous Kerr.

## 1. Stationary two-Killing reduction

Use AdS radius one, so $\operatorname{Ric}_5=-4g_5$. Reduce on the stationary and Hopf generators $\partial_t,\partial_\psi$, where $\psi$ has period $2\pi$. Set

$$
g_5=\lambda_{ab}(d\xi^a+A^a)(d\xi^b+A^b)+D^{-1}g_3,\qquad
D=-\det\lambda>0,\qquad d w_a=D\lambda_{ab}*_{g_3}dA^b .
$$

The reduction requires the two-dimensional Killing plane to be timelike, including through any ergoregion. No one generator must be timelike everywhere. At the background the strict inequality holds everywhere in the open exterior. Differentiating the reduction requires this condition only on each fixed compact patch there, with no uniform neighborhood in the variation parameter extending down to the degenerate horizon. Use orientation $dx\wedge d\theta\wedge d\phi$ for $g_3$ and define the symmetric unimodular matrix

$$
H=\begin{pmatrix}\lambda&0\\0&0\end{pmatrix}
-\frac1D\binom{w}{-1}\binom{w}{-1}^{\!t},\qquad
E=\operatorname{diag}(0,0,1),\qquad \mathcal J=H^{-1}dH .
$$

These are the Maison variables of [Giusto and Saxena, (2.1)–(2.6)](https://arxiv.org/pdf/0705.4484#page=4), with a reversed twist sign. For clarity the cosmological term must also be included. The mixed equations imply closed twist one-forms, equivalently $d(D\lambda_{ab}*_{g_3}dA^b)=0$. On the background quotient interval times $S^2$ these integrate to global potentials, up to constants.

The reduced action density after dualization, apart from volume and divergence terms, is

$$
R_3-\tfrac14\operatorname{tr}(\mathcal J_i\mathcal J^i)-12H_{33}.
$$

Indeed the cosmological term in five dimensions is $+12$ times the volume density, and $\sqrt{|g_5|}=\sqrt{g_3}/D$. It does not affect dualization. For the kinetic term the two-Killing reduction before dualization gives $-\tfrac14\operatorname{tr}[(\lambda^{-1}d\lambda)^2]-\tfrac14(d\log D)^2-\tfrac14 D\lambda_{ab}(dA^a)_{ij}(dA^b)^{ij}$. Treat the field strengths as independent and add $dw_a\wedge dA^a$ to enforce their closure. Eliminating them gives $+(2D)^{-1}\lambda^{ab}dw_a\cdot dw_b$, which completes the matrix kinetic term. Varying by $H^{-1}\delta H$ with vanishing trace gives

$$
\nabla^i\mathcal J_i=24(EH-\tfrac13H_{33}I),\qquad
\operatorname{Ric}_{ij}(g_3)=\tfrac14\operatorname{tr}(\mathcal J_i\mathcal J_j)+12H_{33}(g_3)_{ij}. \tag{1}
$$

Both the projected source and the divergence are self-adjoint with respect to $H$, as required for symmetric matrix variations. Here and below the matrix slots are numbered $1,2,3$.

## 2. Background and harmonic gauge

In [Durkee and Reall, (3.1)–(3.5)](https://arxiv.org/pdf/1012.4805#page=10), set $N=1$, $x=r^2$, $s=r_+^2>0$. Write
$$
m=2s(1+s)^2,\quad a^2=\frac{s(1+2s)}{2(1+s)^2},\quad y=x-s,\quad
c=x+1+2s,\quad B=x^2+x^3+(ma^2-m)x+ma^2=y^2 c .
$$
Choose $a>0$ by orientation. In a local gauge $A^1=0$, $A^2=\tfrac12\cos\theta\,d\phi$, the quotient fields are

$$
\lambda=\begin{pmatrix}-1-x+m/x&-ma/x\\-ma/x&x+ma^2/x\end{pmatrix},
\quad D=B/x,\quad w=\binom{-ma/x}{-x+ma^2/x},\quad
g_3=\tfrac14(dx^2+B\,d\Omega_2^2).
$$
The background radial current $J=BH^{-1}H'$ simplifies to
$$
J=\begin{pmatrix}
ma^2+m+x^2&-2ma&0\\
2ma&x^2-ma^2-m&-1\\
-2ma(3x+1)&-2(x^3-3ma^2x-2ma^2)&-2x^2
\end{pmatrix}.
$$
A prime denotes $d/dx$. [The algebra check](matching.py) verifies $J'=6B(EH-H_{33}I/3)$ and both independent Einstein rows of (1).

Take the scalar harmonic $P_\ell(\cos\theta)$ on the unit sphere, with $L=\ell(\ell+1)$ and $\ell\ge 2$. Set $H^{-1}\delta H=X(x)P_\ell$. Constant changes of twist potential are irrelevant in this harmonic. The trace of $X$ vanishes and $HX$ is symmetric. The other rotational symmetry guarantees axisymmetry of the twist potentials, since their derivatives are invariant and the orbits close.

In the polar part of $4g_3$, a base diffeomorphism with angular component $u(x)\nabla^A P_\ell$ and radial component $v(x)P_\ell$ changes the trace-free angular tensor by $2B u(\nabla_A\nabla_B P_\ell)^{TF}$ and the $xA$ term by $(B u'+v)\nabla_A P_\ell$. This fixes both displacements uniquely by killing these components in sequence. The axial vector sector cannot source the scalar matrix equations. Its angular divergence and trace vanish, and its angular tensor has opposite parity. Equivalently (1) on the round sphere has no orientation tensor in its coefficients. No assumption of circularity is needed for this projection.

With the angular perturbation now pure trace and the mixed polar term zero, the trace-free angular Ricci equation of (1) kills the $xx$ variation. Its only trace-free contribution is $-\tfrac12(\nabla_A\nabla_B\delta(4g_3)_{xx})^{TF}$ since the angular slices have pure-trace second fundamental form, and two-dimensional intrinsic Ricci has pure trace. Thus the remaining polar metric is
$$
4g_3=dx^2+B(1+k(x)P_\ell)\,d\Omega_2^2
$$
to first order. The $xA$ Ricci coefficient is $-k'/2$ by the mixed curvature formula for umbilic slices. On the right it is $\operatorname{tr}(JX)/(4B)$. In the scalar equation the first-order radial matrix current is $BX'+[J,X]$. The volume factor $1+kP_\ell$ contributes $k'J$ after cancellation against the background equation. The necessary system is therefore

$$
\boxed{
\begin{aligned}
 (BX'+[J,X])'-L X-\frac{J}{2B}\operatorname{tr}(JX)
 &=6B\left(EHX-\tfrac13\operatorname{tr}(EHX)I\right),\\
 k'&=-\operatorname{tr}(JX)/(2B).
\end{aligned}} \tag{2}
$$

We only need these necessary equations for exclusion. Other Einstein rows could impose extra restrictions and cannot erase an obstruction found in (2). If $X=0$, $k$ is constant and the angular trace equation gives $(L-2)k=0$, so there is no additional polar constant of this kind for $\ell\ge2$.

## 3. Smoothness at the degenerate horizon

Use a stationary ingoing collar adapted to the horizon generator $\chi=\partial_t+\Omega_H\partial_\psi$ of the background. In a family choose the **same global reduction frame** throughout each exterior, with first field $\chi(\epsilon)-\Omega_H(0)\partial_\psi$ and second field $\partial_\psi$. Thus the generator has fixed coefficients at the horizon. At infinity this prescription allows a rigid change of rotation rates, and possibly a constant time rescaling. For a linear perturbation use the infinitesimal version of this choice.

Those changes have no projection to $\ell\ge2$. In fact the additional torus generator $\partial_\phi$ has Hopf component $\tfrac12\cos\theta$ and horizontal component a Killing field of the unit sphere. A constant tilt of the time axis along it changes the Gram entries by at most an affine function of $\cos\theta$. At fixed horizontal lifts the change in the metric projected perpendicular to the Killing plane is quadratic in the tilt, because the original horizontal lifts are orthogonal to the plane. Multiplication by the determinant $D$ therefore changes $g_3$ only in degrees zero and one at first order. The induced connection change on the sphere from the horizontal tilt is a radial coefficient times $\sin^2\theta\,d\phi$, the axial vector harmonic of degree one. Its curl is proportional to $\cos\theta$ times the area form. The twist variations likewise have no degree $\ell\ge2$. These arguments use the unperturbed fields when varying the frame. Consequently the boundary estimates in §5 can be taken directly in the fixed nonrotating representative after projecting.

Write $\rho$ for an affine Gaussian null coordinate vanishing on the horizon. In an adapted collar $\chi^\flat=d\rho+O(\rho)$, $\chi^2=O(\rho^2)$ and $\chi\cdot\partial_\psi=O(\rho)$. Here $\rho$ and $y$ differ at the background by a smooth nonzero factor. The twist one-forms can also be written, up to an overall orientation, as $\star_5(\chi^\flat\wedge\partial_\psi^\flat\wedge dK_a^\flat)$ for the two Killing fields $K_a$. The $\chi$ form vanishes at the horizon because $d\chi^\flat$ there contains $d\rho$ as a factor. The other twist form is proportional to $d\rho$ there, as follows by the null-frame Hodge star on $d\rho$ times a section three-form. In the indicated harmonic this gives
$$
 \delta w_2=O(y),\qquad \delta w_1+\Omega_H\delta w_2=O(y^2).
$$
The orders here include smooth divisibility.

The quotient metric is $Dg_{ij}-D(\lambda^{-1})^{ab}g_{ia}g_{jb}$. Its $xx,xA,AB$ perturbations are respectively $O(1),O(y),O(y^2)$ by the same collar expansion. Thus the gauge of §2 has smooth $u$ and $v=O(y)$ and preserves the requisite orders. A gauge using division by the lapse without these cancellations need not be regular.

For an explicit regular frame put
$$
 b=x+ma^2/x,\quad \Omega=ma/(x^2+ma^2),\quad
 S=\operatorname{diag}(y,1,y^{-1})
 \begin{pmatrix}1&0&0\\-\Omega&1&0\\-w_1&-w_2&1\end{pmatrix},\qquad
 h=\operatorname{diag}(-c/(xb),b,-x/c).
$$
Then $H=S^t h S$. The matrix $Y=SXS^{-1}$ is smooth at the horizon. Indeed $hY=S^{-t}\delta H S^{-1}$ in the selected harmonic. The top two rows and columns use the inner products in the frame $(\partial_t+\Omega\partial_\psi,\partial_\psi)$ divided by $y^2,y,1$ respectively. The twist entries use $\delta w_1+\Omega\delta w_2$ divided by $y^2$ and $\delta w_2$ divided by $y$, times smooth factors. The last diagonal uses $\delta D/D$. All are smooth by the preceding estimates. Replacing $\Omega,w$ in $S$ by their fixed horizon values also gives a regular frame since $w_1'+\Omega w_2'=0$ and the transition has a smooth invertible limit.

## 4. The smooth solution space and its horizon amplitude

Put $\mathcal D=y\partial_x$, $R=(\mathcal DS)S^{-1}$ and $Z=SJS^{-1}/(yc)$. The relations
$$
R=\begin{pmatrix}1&0&0\\-\Omega'&0&0\\0&b/x&-1\end{pmatrix},
\qquad
Z=h^{-1}(\mathcal Dh+R^th+hR)
$$
show regularity. With $P=\mathcal DY+[Z-R,Y]$, (2) becomes

$$
\mathcal DP=-(1+y/c)P+[R,P]+(L/c)Y+\tfrac12 Z\operatorname{tr}(ZY)
 -\frac{6x}{c}\left(EY-\tfrac13Y_{33}I\right). \tag{3}
$$

Here $SEHS^{-1}=-x E/B$. At $y=0$ a further constant diagonal conjugation makes both subdiagonal entries of $R_0$ equal to one. Up to an irrelevant common factor $h_0$ then becomes $\operatorname{diag}(1,-2(1+2s)/c_0,4(1+2s)(1+s)/c_0^2)$ with $c_0=1+3s$. This follows by multiplying consecutive ratios $h_{i+1}/h_i$ by the squares of the corresponding original subdiagonal entries. For the indicial equation at exponent $p$, use $Z_0=R_0+h_0^{-1}R_0^t h_0$ and $P_0=pY_0+[Z_0-R_0,Y_0]$.

On the five-dimensional space of trace-free $h_0$-self-adjoint $Y_0$, at $L=6+10s$ the indicial determinant from (3) is $tAB/c_0^4$ with $t=p(p+1)$ and
$$
\begin{aligned}
 A&=c_0^2t^2-(132s^2+122s+26)t+388s^2+436s+120,\\
 B&=c_0^2t^2-(78s^2+68s+14)t+100s^2+100s+24 .
\end{aligned}
$$
Here $A,B$ denote just the determinant factors. [Exact calculation](matching.py) checks this factorization. The zero at $p=0$ is simple, with $Y_0=\operatorname{diag}(1,-2,1)$ up to scale. There are no positive integer roots when $s>0$ is rational. At $p=1,2,3$ substitution gives

| $p$ | $A$ | $B$ |
|---:|---|---|
| 1 | $8(4s+3)(5s+3)$ | $-4s(5s+3)$ |
| 2 | $-80s(s+1)$ | $-4(11s^2+23s+6)$ |
| 3 | $4(25s^2-41s-12)$ | $4s(115s+37)$ |

The possible positive root for $p=3$ is irrational. For $p\ge4$, both factors have positive nonzero coefficients after writing them as polynomials in $s,t-20$. Thus no smooth solution with zero horizon data can first appear in a positive Taylor order. Nor can a nonzero solution be flat there. Equations (3) and $\mathcal DY=P-[Z-R,Y]$ form a first-order system with bounded coefficients in $\log y$ as $y\downarrow0$. Grönwall propagation from $y$ up to any fixed small positive point can amplify by at most a fixed inverse power of $y$. This excludes flat nonzero solutions. In particular the response to any given horizon amplitude is unique within the smooth class. This argument does not exclude fractional powers when smoothness is relaxed.

**Identifying the non-affine amplitude.** To avoid mixing the two radial and orbit variables, write $\mu=\cos\theta$ for the background interval coordinate of the near-horizon equations. At a homogeneous seed it agrees with the normalized volume coordinate up to reversal. Return temporarily to the near-horizon normalization $\Lambda=-1,\ c_{\rm base}=1$. The constant rescaling of length cancels in the ratios below. The unperturbed warp value is $m_0=s/(1+3s)$ and $Q_0=(1-3m_0)(1-\mu^2)$.

The [bifurcation equation](../../BIFURCATION.md) says that $\delta(G'''/G)$ is a nonzero multiple of the degree-$n$ Jacobi polynomial with parameters $(3,3)$ for a transverse variation toward the extra family. Its triple primitive has nonzero Legendre coefficient of degree $\ell=n+3$, since the polynomial has exact degree $n$. The free quadratic and lower terms cannot change this coefficient. The seed condition is $s=(n+1)(n+6)/10$, equivalently $L=\ell(\ell+1)=6+10s$.

Write $\mathcal P$ for the squared length of the distinguished near-horizon torus vector, denoted by $P$ in [the geometric reconstruction](../../GEOMETRY.md). Linearization of $\mathcal P=G(QG'/G)'+2G(1-G)$ yields
$$
 \delta\mathcal P=(Q_0\,\delta G')'+(2-4m_0)\delta G,\qquad
 \mathcal P_0=2m_0(1-m_0).
$$
Primes here mean $\mu$ derivatives. The Legendre equation gives
$$
 \frac{\delta\mathcal P_\ell}{\mathcal P_0}
 =\frac{-(1-3m_0)L+2-4m_0}{2m_0(1-m_0)}\,\delta G_\ell
 =-2\frac{\delta G_\ell}{m_0}.
$$
At the homogeneous seed the distinguished vector is proportional to $\partial_\psi$. Varying that vector contributes only degrees zero and one to its squared length because it remains a constant linear combination of torus generators. Changes of orbit coordinate do not affect the first variation of a background constant. The result is precisely the fractional change of the horizon Hopf length squared, i.e. $Y_{22}(0)$. Thus $\delta G_\ell=m_0$ gives the normalization $\operatorname{diag}(1,-2,1)$. A nonzero variation toward the non-affine family cannot be hidden as a pure-gauge solution of (2).

## 5. Fixed conformal boundary

Take a nonrotating frame and a common defining function fixing the round boundary representative. For example, one can use Fefferman–Graham gauge in an outer collar with the radial variable chosen as a function of the defining function agreeing with the background $x$. It suffices that the unphysical metric and its first two scaled radial derivatives differ from their boundary values by $O(x^{-1})$, with the angular derivatives used here controlled. Only a necessary boundary condition is needed.

Before fixing the polar gauge, in such coordinates $\delta\lambda=O(1)$, $\delta A^a_A=O(x^{-1})$, $\delta(4g_3)_{xA}=0$ and $\delta(4g_3)_{AB}=O(B/x)$. Thus $u=O(x^{-1})$, $u'=O(x^{-2})$, $v=O(x)$ in §2. Since $\lambda=x\operatorname{diag}(-1,1)+O(1)$, the resulting radial displacement contributes a leading common scale to $\lambda^{-1}\delta\lambda$. Its 12 entry tends to zero. The Hopf connection can have a radial gauge term after the base diffeomorphism, but the Killing inner products are scalars on the base. A stationary rigid change of the asymptotic generator has no component at $\ell\ge2$.

In the outer collar the radial derivative of each twist variation before gauge fixing is $O(x^{-1})$ by $dw=D\lambda *_{g_3}dA$ and the preceding estimates. Indeed $D\lambda=O(x^3)$ while the star on angular two-forms costs $O(B^{-1})=O(x^{-3})$, and the relative metric variations are $O(x^{-1})$. After the radial displacement $v w'$ this gives at most $\delta w=O(x)$. The Schur identities in the original Killing basis are
$$
 X_{\mathrm{top},3}=\lambda^{-1}\delta w/D,\qquad
 \lambda^{-1}\delta\lambda=X_{\mathrm{top},\mathrm{top}}+X_{\mathrm{top},3}w^t .
$$
They follow by conjugating $H$ by the lower triangular matrix with last row $(-w^t,1)$. In particular $X_{\mathrm{top},3}=O(x^{-2})$ and $w=O(x)$. The boundary condition therefore requires

$$
 \boxed{\lim_{x\to\infty}X_{12}=0.}
$$

The [closed-form solution](response.md) instead gives, for the unit amplitude of §4 in unscaled time,
$$
 \lim_{x\to\infty}X_{12}
 =-3(1+3s)\sqrt{\frac{1+2s}{2s}}\ne0.
$$
This excludes the specified linearized matching at every homogeneous bifurcation seed. Changing orientation can reverse the displayed sign. The obstruction is its nonvanishing. There is no assertion about all exteriors of either finite-amplitude example in [the separate spectrum study](../spectrum/README.md).

Run **python3 -B matching.py** from this directory with SymPy installed for the algebra accompanying §§2–4. The checks do not replace the geometric assumptions or prove nonlinear uniqueness.

