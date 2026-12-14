# Exact stationary response from an extremal Kerr–AdS₅ horizon to infinity

## Result and hypotheses

Take the homogeneous equal-spin seed of any order $n\ge0$ of the [non-affine near-horizon bifurcation](../../BIFURCATION.md), in units of the AdS radius. Use the [full exterior and regularity hypotheses](matching.md#hypotheses-and-scope) and the nonrotating time $t$. In particular the variation solves the stationary biaxial linearized vacuum equations, is smooth at a degenerate horizon, and the two ends are varied in compatible regular charts. Fix the spherical cover. Set
$$
 s=r_+^2=\frac{(n+1)(n+6)}{10},\qquad \ell=n+3,\qquad
 L=\ell(\ell+1)=6+10s,\qquad m_0=\frac{s}{1+3s}.
$$
In the near-horizon normalization $\Lambda=-1$ let $\alpha=[\delta G]_\ell/m_0$, where brackets mean the coefficient of $P_\ell(\mu)$, $\mu=\cos\theta$. Orient the Hopf angle $\psi$ for positive rotation. A transverse non-affine variation has $\alpha\ne0$ by [§4 of the matching calculation](matching.md#4-the-smooth-solution-space-and-its-horizon-amplitude). Varying the two Kerr parameters does not change $\alpha$.

**Linear obstruction.** In the gauge of that calculation the necessarily induced boundary component is
$$
 \boxed{\displaystyle
 \lim_{x\to\infty}\frac{[\delta g_{t\psi}]_\ell}{x}
 =3(1+3s)\sqrt{\frac{1+2s}{2s}}\,\alpha,\qquad x=r^2 .}
 \tag{1}
$$
The same result holds for a gauge invariant defined below. A fixed Einstein-static conformal boundary requires a zero on the left. Thus there is **no such transverse differentiable family of exteriors** through any of these Kerr seeds with standard global AdS boundary conditions. The two first coefficients per unit $\alpha$ are $11.373653766490$ and $18.173450022334$. Reversing an angle or the interval orientation can change a sign.

There is an explicit regular solution of the *linearized* equations when the boundary metric can change. We give it here so (1) can be verified without integrating a boundary value problem. This does not imply nonlinear existence with a deformed boundary. It gives no bound on the response at a finite value of the branch parameter.

## Compact radial system

Use the notation of [matching, §§1–2](matching.md#1-stationary-two-killing-reduction) with $c_0=1+3s$, $y=x-s$, $B=y^2(y+c_0)$, $D=B/x$, $M=2s(1+s)^2$, $d=Ma^2=s^2(1+2s)$ and $e=(Ma)^2=Md$. The code calls $c_0$ simply $c$. For rational arithmetic first apply the constant congruence $\operatorname{diag}(1/(Ma),1,1)$ to the Maison matrix $H$. This scales the time basis to $T=Ma\,t$, retaining the original volume normalization $D$. In this basis
$$
 \lambda=\begin{pmatrix}(-1-x+M/x)/e&-1/x\\-1/x&x+d/x\end{pmatrix},\qquad
 w=\binom{-1/x}{-x+d/x},\qquad
 H=\operatorname{diag}(\lambda,0)-D^{-1}\binom{w}{-1}\binom{w}{-1}^{\!t}.
$$
The last term denotes the outer product. Write $J=BH^{-1}H'$ and $X=H^{-1}[\delta H]_\ell$. The constant scaling acts on both by similarity.

Freeze the triangular part of the regular [horizon frame](matching.md#3-smoothness-at-the-degenerate-horizon) at $y=0$. Put
$$
 S=\operatorname{diag}(y,1,y^{-1})
 \begin{pmatrix}1&0&0\\-1/(s^2+d)&1&0\\1/s&-2s^2&1\end{pmatrix},
 \quad Y=SXS^{-1},\qquad \mathcal D=\operatorname{diag}(1,0,-1).
$$
The transition from the moving frame is smooth and invertible since $w_1'+w_2'/(x^2+d)=0$. The 22 entry of $Y(0)$ equals the fractional variation of the squared horizon Hopf length. In particular this entry is $-2\alpha$.

The compact variable $z=y/(y+c_0)$ is named $t$ in [response.py](response.py). Denote $y\partial_y=z(1-z)\partial_z$ by a dot. The two matrices
$$
 Z=\frac{SJS^{-1}}{y(y+c_0)},\qquad C=6y^2 S E H S^{-1},\qquad E=\operatorname{diag}(0,0,1)
$$
are affine in $z$. The function **frame** in the script checks them directly. Equation (2) of the matching note reads
$$
 \begin{aligned}
 \dot Y&=P-[Z-\mathcal D,Y],\\
 \dot P&=-(1+z)P+[\mathcal D,P]+\frac{L(1-z)}{c_0}Y
          +\tfrac12Z\operatorname{tr}(ZY)+CY-\tfrac13\operatorname{tr}(CY)I .
 \end{aligned} \tag{2}
$$

**Uniqueness.** Both $Y,P$ are smooth at $z=0$. Even before imposing symmetry and trace, the $18\times18$ coefficient matrix at zero has characteristic polynomial
$$
 c_0^{-8}\,q(c_0q-L)^2 A(q)B_*(q)^2,\qquad q=p(p+1),
$$
where
$$
 \begin{aligned}
 A(q)&=c_0^2 q^2-(132s^2+122s+26)q+388s^2+436s+120,\\
 B_*(q)&=c_0^2 q^2-(78s^2+68s+14)q+100s^2+100s+24 .
 \end{aligned}
$$
The zero root is simple. For positive integer $p\le4$ the only factor with a possible positive root in $s$ is $A(12)=4(25s^2-41s-12)$, whose roots are irrational. For $p\ge5$ the nonzero coefficients of the three factors in $s,p-5$ are positive. This proves nonresonance in this particular angular channel at every seed. It makes no assertion about other harmonics. The Taylor recursion fixes every derivative after the normalization. Any remaining flat solution vanishes by the bounded-coefficient Grönwall estimate in $\log y$ from [matching §4](matching.md#4-the-smooth-solution-space-and-its-horizon-amplitude). The open exterior has no further singular point at finite $y>0$.

## One logarithm suffices

Normalize $\alpha=1$. Let $Y_j$ be the first Taylor coefficients in $z$, indexed from zero. Define
$$
 \mathcal R(z)=1+\frac{1-z}{z}\log(1-z)-\frac{z}{2}-\frac{z^2}{6}
             =\sum_{j\ge3}\frac{z^j}{j(j+1)}.
$$
Thus $\dot{\mathcal R}=-\mathcal R+z^3/3$, with endpoint values $0,1/3$. The exact solution is
$$
 Y=Y_0+zY_1+z^2Y_2+
       A_3\frac{z^3}{1-z}+H_3\mathcal R(z),\qquad
 A_3=-3s(s+1)(2s+1)c_0^2\,e_{12}.
 \tag{3}
$$
Here $e_{12}$ is the elementary matrix. All entries are given in **closed_form** in [response.py](response.py). Equivalently, write the right hand side of (2) as $(M_0+zM_1+z^2M_2)v$ for $v=(Y,P)$. Solve $M_0 v_0=0$ with $(Y_0)_{22}=-2$. For $1\le j\le4$ use
$$
 (jI-M_0)v_j=((j-1)I+M_1)v_{j-1}+M_2v_{j-2},\qquad v_{-1}=0.
$$
Then $H_3=30(Y_3-Y_4)$ and $A_3=Y_3-H_3/12$. The finite recursion helps find the formula. The proof substitutes (3) into (2), eliminates $\dot{\mathcal R}$, and checks every rational residual, the trace and the symmetry of $HX$ identically. This step verifies the entire series.

## The boundary observable

In the scaled basis $X=S^{-1}YS$ has $X_{12}\to-3s(s+1)(2s+1)c_0$ and $y X_{13}\to0$. By the Schur identity
$$
 N=\lambda^{-1}\delta\lambda=X_{1:2,1:2}+X_{1:2,3}w^t
$$
in this harmonic, $N_{12}$ has the same limit. Undoing the time scaling divides this entry by $Ma$, and $N_{22}$ is bounded. Since the unscaled Gram matrix has leading part $x\operatorname{diag}(-1,1)$, (1) follows.

One can test the answer at fixed Hopf circumference, without estimating a radial gauge transformation. In the **original** time basis let
$$
 b=\lambda_{\psi\psi}=x+d/x,\qquad q=\lambda_{t\psi}/b=-Ma/(x^2+d),\qquad
 \mathcal I_\ell=\left[\delta q-\frac{q'}{b'}\delta b\right]_\ell .
$$
This is defined near infinity. An arbitrary base displacement changes $q,b$ by the same radial displacement times $q',b'$, so it cancels. Changes of local fibre section do not change the Gram matrix. A rigid change of time direction by rotations has degree at most one. Exactly $\delta q=-D N_{12}/b^2$, and here $\delta b=O(x)$, $q'/b'=O(x^{-3})$. Thus $\mathcal I_\ell$ has limit (1). A fixed round conformal end has $\mathcal I_\ell\to0$ in the nonrotating frame.

There is also a boundary-only test for an infinitesimal pure diffeomorphism plus Weyl rescaling of the Einstein cylinder. Write its generator as $(f,Z)$ with $Z$ spatial. Stationarity of the spatial metric variation forces $\partial_t Z$ to be conformal Killing on the unit $S^3$. The time-space component is then $(\partial_t Z)^\flat-df$ with the spatial differential. On the round sphere a conformal Killing field is a sum of a Killing field and a gradient, by the conformal Killing equation and its divergence. The test field $P_\ell(\mu)\partial_\psi$ is divergence free. Its pairing with any Killing field also integrates to zero, by averaging over the two rotations, then using orthogonality to $1,\mu$. Thus a pure change of boundary coordinates and scale cannot produce (1).

## Reconstructing and checking the bulk perturbation

In the scaled basis, suppress the common Legendre factor in scalar coefficients. Set $d_D=\delta\log D$, $k$ the angular trace coefficient of $4g_3$, and $\delta A=\mathbf a\,*_2dP_\ell$. With the sphere orientation of the matching note, $*_2dP_\ell=-(1-\mu^2)P_\ell'(\mu)d\phi$. Use
$$
 \begin{aligned}
 \delta\lambda&=\lambda N,&
 \delta w&=D\lambda X_{1:2,3},&
 d_D&=w^tX_{1:2,3}-X_{33},\\
 k'&=-\operatorname{tr}(ZY)/(2y),&
 k&=\frac{2B'k'+Bk''+6x d_D}{L-2},\\
 \mathbf a&=-\frac{x}{2L}\lambda^{-1}
       \left(\delta w'-(d_D-k)w'+\frac{\delta\lambda_{:,2}}{x}\right).
 \end{aligned}
$$
These determine the metric in the two-Killing ansatz of the matching note. The added one-form on the sphere is globally smooth, so the Hopf transition functions are unchanged. [lift.py](lift.py) verifies the dualization and remaining Einstein equations, including $\mathbf a'=-\lambda^{-1}\delta w/(2D)$.

For the future horizon let $\chi=(1,1/(x^2+d))$ in scaled coordinates and change the two Killing differentials by $d\xi=d\xi_{\rm in}-\sqrt{eb}\,\chi\,dx/(2D)$. All coefficients $\delta\lambda,d_D,k,\mathbf a$ are regular. The script checks
$$
 2d_D-\delta b/b=O(y^2),\qquad (\delta\lambda\,\chi)_2=O(y^2),
 \qquad d_D(0)=-1,\qquad (\delta b/b)(0)=-2.
$$
Since $\lambda\chi=(-D/(eb),0)^t$ and $\chi^t\delta\lambda\chi=-D(d_D-\delta b/b)/(eb)$, the mixed radial components are regular and the $xx$ variation is $-(2d_D-\delta b/b)/(4D)$ times $P_\ell$. The horizon generator $\chi(0)$ differs from $\chi(x)$ by $O(y)$ in the fibre direction only. Its norm variation is $O(y^2)$ and its tangential cross terms vanish at the horizon. This checks smoothness and degeneracy directly.

[bulk_check.py](bulk_check.py) gives a separate coordinate check. Starting with the metric and its variation, it differentiates the five-dimensional connection using only the Legendre equation and the derivative rule for $\mathcal R$. Both $\operatorname{Ric}+4g$ and its variation must vanish in all 15 components as rational identities in $s,y,\mu,\mathcal R,P_\ell,P_\ell'$. This check tests the existence of the displayed linearized solution. The exclusion of a second smooth solution rests on the necessary system (2) and the horizon argument.

## Extent of the exclusion

The same contradiction applies at a finite first differing order $j$ if a smooth family agrees with a Kerr family **as full exterior metrics** through order $j-1$ in compatible gauges and its order-$j$ horizon difference has $\alpha\ne0$. Subtract the two order-$j$ Einstein equations. All lower terms cancel, leaving exactly the linear problem at the common seed. Agreement just of the horizon data through the preceding orders would need an extra uniqueness argument. A general smooth tangency, fractional horizon powers, a disconnected branch, an unequal-spin starting point or loss of exterior symmetry is outside the basic linear test.
