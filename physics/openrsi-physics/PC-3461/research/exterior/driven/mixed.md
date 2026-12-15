# Quadratic response on tilted rays of the first branch

Use the notation of the [even-seed calculation](../deformed/README.md#reduction-and-forcing) and [linear solution](../response.md). We take $s=3/5$, $c=1+3s$, $e=2s^3(s+1)^2(2s+1)$, $t=y/(y+c)$ and $\xi=(1-t)/c$. The dot is $y\partial_y$. Use $f=P_3(\mu)$ and $g=P_1(\mu)=\mu$.

## Two linear directions

Put $m=s/c=3/14$. The normalized warp has
$$
 G=m+\tau(m\mu^3/6+a\mu)+O(\tau^2)
   =m+\epsilon m f-\frac5{14}\delta g+O(\tau^2),
\qquad \epsilon=\tau/15,\quad \delta=-\frac{14}5(a+3/140)\tau .
$$
All amplitude coefficients below are ordinary Taylor coefficients. The pure $f$ solution uses the exact frame matrix $Y$ and current $V$ in the [linear calculation](../response.py), zero radial log lapse and angular log scale $k f$ with
$$
 k=\tfrac{375}8 R+\tfrac{125}{16}t^2+\tfrac{25}2 t-\tfrac9{25},
 \qquad R=1+\tfrac{1-t}t\log(1-t)-\tfrac t2-\tfrac{t^2}6 .
$$
The second direction uses [the unequal-spin Kerr derivative](linear_tilt.md) with matrices $W,M$, log lapse $g$ and zero angular scale. The linear Kerr term has no physical boundary deformation. Both linear solutions are in a reduction frame following the horizon generator.

To identify the first direction, recall $h=K^\flat/G-d\log G$. Thus $\operatorname{div}h=-\Delta\log G$. Also at the constant-warp seed the identity $F=P/G^2-1/G$ gives $\delta(1/G)=\delta(|h|^2-F)$ because $|d\log G|^2$ has zero first variation. These are equivariant scalar operations, so a single degree-three perturbation gives only that degree in $\delta G$. The [horizon amplitude](../matching.md#4-the-smooth-solution-space-and-its-horizon-amplitude) fixes its coefficient to $m$. The section reconstruction determines the other horizon data up to gauge. The [radial uniqueness argument](formal.md) therefore identifies the full first-order exterior modulo the chosen frame and coordinates. At order two pure Kerr variation contributes no invariant harmonics, since the exact Kerr metric has round infinity. Reflection makes the non-affine amplitude odd in the ray parameter, and any affine change at second order is again a Kerr variation. Hence the even degrees of interest come just from $\epsilon^2$ and $\epsilon\delta$.

## The degree-three self-interaction

Use the [quadratic equations](../deformed/README.md#reduction-and-forcing) with $\ell=3$, $L=12$, $s_1=0$ and $j=2,4,6$. There is a direct independent check of the horizon log Hopf length. In the volume coordinate the first-order $G_1=m f$ has $Q_1''=6G_1$, so $Q_1'(\pm1)=0$ by orthogonality to degrees zero and one. With $\mathcal P=G(QG'/G)'+2G(1-G)$ we have $\mathcal P_1/\mathcal P_0=-2f$. Therefore the first variation of each coefficient $2G\sqrt{\mathcal P}/|Q'|$ in the primitive rods vanishes. The relative tilt of the Hopf generator and the distinguished vector is zero at first order. A second-order change of this vector can affect only degrees zero and one at the homogeneous seed.

As the area density at the horizon varies by $k(0)f$, the volume coordinate is $\mu+\epsilon k(0)\int_{-1}^{\mu} f+O(\epsilon^2)$. Thus $[\log\mathcal P]_{\epsilon^2}$ evaluated with this change must equal the log Hopf-square coefficient in each of the three even degrees. The numerical transfer starts with **exact rational data**. [second.py](second.py) verifies this horizon identity using the Jacobi and warp equations. It also checks the quadratic current by writing $H$ additively instead of exponentially, shifting the second frame matrix by $[f^2]_jY^2/2$. The matrix system has no indicial roots at nonnegative integers in these degrees. The [adjoint transfer](../deformed/README.md#certified-transfer-to-infinity) with 352 terms gives the following rotation coefficients per $\tau^2$ on the pure ray $a=-3/140$.

| Degree | Rotation |
|---:|---:|
| 2 | $+0.508548838692656$ |
| 4 | $-0.976607812758172$ |
| 6 | $-1.107756252591472$ |

## Mixed equation in degrees two and four

Use the exponential parametrization of the Maison field with first-order terms $\epsilon Yf+\delta Wg$ in the regular frame and mixed term $\epsilon\delta\sum U_j P_j$. Let $a_j$ be the mixed log lapse and $k_{2j}$ the mixed log angular scale. For this paragraph put
$$
 h_j=[fg]_j,\quad b_j=[f'g']_{P_j''},\quad
 d_j=[gf']_{P_j'},\quad e_j=[fg']_{P_j'},\quad
 r_j=[(1-\mu^2)f'g']_j.
$$
All brackets are coefficients in the indicated polynomial basis, using Legendre polynomials when no derivative is shown. Here $d_j+e_j=h_j$, $j(j+1)(d_j-e_j)=10h_j$, $2r_j=(14-j(j+1))h_j$. In increasing degree the five coefficients are $(3,-1,4,-1,12)/7$ and $(4,1,3,1,-12)/7$.

Write $Q_j=\dot U_j+[Z-\mathcal D,U_j]$, $\mathcal L J=\dot J+(1+t)J-[\mathcal D,J]$ and $\Sigma=([V,W]+[M,Y])/2$. The radial current has mixed term $Q_j+h_j\Sigma$. The angular current has $\partial_A\sum U_jP_j+[Y,W](g\partial_A f-f\partial_Ag)/2$. The trace-free angular and mixed Ricci rows then give
$$
\begin{aligned}
 a_j&=b_j(k-\operatorname{tr}(YW)/2),\\
 \beta_j=\dot k_{2j}+\tfrac12\operatorname{tr}(ZU_j)
 &=(2+t)a_j+e_j\dot k-\tfrac{d_j-e_j}4\operatorname{tr}(Z[Y,W])\\
 &\quad-\tfrac{e_j}2\operatorname{tr}(VW)-\tfrac{d_j}2\operatorname{tr}(MY).
\end{aligned}
$$
The $k$ in the first line comes from the conformal change of the angular Hessian of the tilt lapse. The matrix equation is
$$
 \mathcal L Q_j=j(j+1)\xi U_j+\operatorname{tf}(CU_j)+\tfrac12\operatorname{tr}(ZU_j)Z+F_j,
$$
where
$$
\begin{aligned}
 F_j={}&2a_j\operatorname{tf}(C)+(\dot a_j-\beta_j)Z\\
 &+h_j\left[\operatorname{tf}\big(C(2Y+(YW+WY)/2)\big)-\mathcal L\Sigma-\dot k M\right]\\
 &+\xi\big[h_j(5[Y,W]+24Y-2kW)-r_jY\big].
\end{aligned}
$$
The last line includes the divergence of the angular commutator, the lapse gradient and the first variation of the multiplier $e^{2a-k}$ on the angular Laplacian. The mixed forcing reduces to a polynomial in $t$ and $R$ linear in $R$.

[tilt.py](tilt.py) solves this equation exactly. In each degree write the 18-vector as a polynomial of degree at most five, plus a constant vector divided by $1-t$, plus $R$ times a polynomial of degree at most two. Determine the pole and the three $R$ coefficients from Taylor orders 6–9, and the polynomial from orders 0–5. Substitution verifies the full rational identity using $\dot R=t^3/3-R$ and the exact initial value. The same indicial test as for the self-interaction gives uniqueness. [tilt_constraints.py](tilt_constraints.py) checks the radial and angular trace Einstein rows at every radius. The pole residues $p_j=\lim(1-t)(U_j)_{12}$ are $-672462/3125$ and $624477/6250$.

## From the mixed solution to the invariant

Use $B,C_1$ for the degree-three first-order $b/x$ perturbation and angular shift coefficient as in the [boundary calculation](../deformed/README.md#from-the-pole-to-the-boundary-observable). Temporarily measure rotation multiplied by $\sqrt e$. The linear coefficients are $J=3cs(s+1)(2s+1)$ in degree three and $K=-12/25$ in degree one. The tilt changes $b/x$ by $g$ and the latitude by $3(1-\mu^2)/2$, so its angular shift coefficient is $-3/4$.

The same Schur identity as in the pure calculation applies. The product with a twist variation vanishes in the limit since the first-order 13 entries in the original matrix are $O(y^{-2})$ and the twist variations are $O(y)$ at infinity. Directly $(1-t)(YW+WY)/2$ has the same limit as $(1-t)Y$. This adds $h_jJ$ in the numerator and cancels the tilt variation of the denominator. After the first-order latitude corrections one obtains
$$
 \sqrt e\,[q]_{\epsilon\delta,j}
 =-p_j/c-h_j B K+2r_j(C_1 K-3J/4)
 =
 \begin{cases}
 5391/250 & j=2,\\
 16053/1250 & j=4 .
 \end{cases}
$$
Converting $\epsilon\delta/\tau^2=-14(a+3/140)/75$ gives the [reported coefficients](README.md#the-first-branch). Terms due solely to rigid rotation are affine in the **final** latitude and drop out.
