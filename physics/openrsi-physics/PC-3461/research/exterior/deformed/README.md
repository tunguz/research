# Quadratic boundary rotation from a smooth non-Kerr horizon

## Driven problem and result

In units $\mathrm{Ric}=-4g$, prescribe the reflection-symmetric $n=1$ bifurcating horizon through the equal-spin Kerr–AdS seed $s=r_+^2=7/5$. Use the smooth stationary biaxial branch on the spherical cover, expanded in ordinary powers of $\tau=(G'''/G)'(0)$ in normalized horizon volume coordinates. Allow the full boundary conformal metric to vary, including the [required logarithms in the expansion](../source_shape/). The [formal exterior construction](../driven/formal.md) addresses existence coefficient by coefficient. Here we calculate a specific observable at infinity by solving the quadratic equations all the way from the horizon.

Let $T$ be physical time with the moving Kerr normalization described below. Use the fixed Hopf coordinates in which the seed fibre form is $d\psi+\mu\,d\phi/2$. On the boundary form the two ratios
$$
 u=\frac{2g_{\psi\phi}}{g_{\psi\psi}},\qquad
 q=\frac{g_{T\psi}}{g_{\psi\psi}} .
$$
The seed has $u=\mu=\cos\theta$. Using $u$ as the argument makes $q(u)$ independent of latitude reparametrizations and conformal representative. A rigid rotation changes $q$ by an affine function of $u$. In the reflection-symmetric frame remove the constant by subtracting the mean in $u$. With $P_j=P_j(u)$ the resulting rotation is
$$
\begin{aligned}
 q={}&0.173080476403185\,\tau P_4\\
 &+\tau^2\big(
 0.025040310502097 P_2+0.006828401945540 P_4\\
 &\hspace{44pt}-0.067754289041635 P_6-0.048084339030915 P_8\big)
 +O(\tau^3).
\end{aligned}
$$
Numbers are rounded within $5\cdot10^{-16}$, with the series interpreted formally. In particular the forced rotation already departs from a single harmonic at order two. A change of time scale or amplitude beginning with the identity at leading order can alter the quadratic $P_4$ number alone. This is a calculation of **one component of the induced boundary geometry**. The other components are also allowed to respond. The calculation implies neither solvability for a given boundary metric nor convergence at any finite amplitude.

Run `python3 research/exterior/deformed/source.py` with SymPy and python-flint, assertions enabled. The code checks the horizon compatibility and independent horizon normalization exactly, encloses the four radial transfers with Arb and tests the same transfer against the exact linear solution. [shape.py](shape.py) and [source.py](source.py) also implement the shared equations for [the degree-three seed](../driven/).

## Reduction and forcing

Use the [two-Killing reduction](../matching.md#1-stationary-two-killing-reduction) and [explicit linear response](../response.md#compact-radial-system), including their scaled time basis $\sqrt e\,T$ and regular triangular frame $S$. Move the reference Kerr solution with
$$
 s=\frac75+s_1\epsilon+O(\epsilon^2),\quad
 c=1+3s,\quad y=x-s,\quad t=\frac y{y+c},\quad
 \xi=\frac{1-t}c,\quad \dot{}=y\partial_y=t(1-t)\partial_t .
$$
The physical time convention removes the homogeneous first-order boost relative to this moving seed. Choose the rigid frame to track the horizon generator and adjust the two constant twist potentials at the horizon. With the first-order affine variation absorbed in $s$, the first-order inhomogeneous field is the degree-four solution with unit fractional warp coefficient. Indeed the linearized normalized horizon warp is a constant plus $P_4$ on this symmetric slice. The linear solution realizes the corresponding non-affine amplitude, and its degree-four type excludes changes to either affine parameter. Smooth exterior uniqueness at this order follows in the fixed horizon gauge from the [seed recursion](../driven/formal.md#2-first-solve-at-the-horizon-as-a-double-series).

Use $P=P_\ell(\mu)$, $\ell=4$, $L=\ell(\ell+1)=20$, $L_j=j(j+1)$. Write, through order two,
$$
\begin{aligned}
 4g_3&=e^{2a}dy^2+y^2(y+c)e^k d\Omega_2^2,\\
 a&=\epsilon^2\sum a_j P_j,\qquad
 k=\epsilon k_1P+\epsilon^2\sum k_{2j}P_j,\\
 H&=H_0(s)\,S^{-1}\exp\!\left(\epsilon YP+\epsilon^2\sum U_j P_j\right)S.
\end{aligned}
$$
Only the projected polar equations for $j=2,4,6,8$ are needed. The monopole decouples and axial components at second order cannot enter these projections. At each order the polar gauge is fixed by the two linear displacements of [matching §2](../matching.md#2-background-and-harmonic-gauge), after accounting for lower-order terms. Smoothness in the regular horizon frame is preserved. Indeed, for the aligned generator the Gram entries involving it vanish to orders two and one and the two relative twists vanish to orders two and one by the same null-frame identity as at first order. The quotient metric entries in radial, mixed and angular slots are $O(1),O(y),O(y^2)$, so the angular displacement is smooth and the radial displacement is $O(y)$. These orders are preserved under composition, hence apply at second order as well.

Use $Y=Y(s,t)$, $Z,C,\mathcal D$ of the linear response. Continue the unit solution in $s$ with its formal eigenvalue $6+10s$ while holding the actual harmonic fixed. This gives the detuning term below. In quadratic products evaluate all fields at $s=7/5$. The exact linear trace is
$$
 k_1=(33750R+5625t^2+8100t-392)/840,\quad
 R=1+\frac{1-t}t\log(1-t)-\frac t2-\frac{t^2}6 .
$$
It has $\dot k_1=-\mathrm{tr}(ZY)/2$ and $k_1(0)=-6s/(L-2)$. For the projection define $f_j=[P^2]_j$ and $b_j$ by $(P')^2=\sum b_j P_j''$ with primes in $\mu$. The latter identity implements the trace-free angular projection. Define
$$
 V=\dot Y+[Z-\mathcal D,Y],\quad Q_j=\dot U_j+[Z-\mathcal D,U_j],\quad
 \mathcal L W=\dot W+(1+t)W-[\mathcal D,W].
$$
Let $\mathrm{tf}$ remove the matrix trace. For the currents $J=S(H^{-1}\dot H)S^{-1}$ and $J_A=S(H^{-1}\partial_A H)S^{-1}$ the exponential gives
$$
 J=Z+\epsilon VP+\epsilon^2\sum(Q_j+f_j[V,Y]/2)P_j,\qquad
 J_A=\epsilon Y\partial_A P+\epsilon^2\sum U_j\partial_A P_j .
$$
The angular trace-free and mixed Ricci equations use respectively
$-(\nabla_A\nabla_B a)^{TF}$ and $-e^a\partial_A[e^{-a}(2+t+\dot k)]/2$ on the left, with the latter multiplied by $y$ relative to the $yA$ component. Thus
$$
 a_j=-b_j\,\mathrm{tr}(Y^2)/4,\qquad
 \dot k_{2j}=(2+t)a_j-\mathrm{tr}(ZU_j)/2-f_j\,\mathrm{tr}(VY)/4 .
$$
In the scalar matrix equation the left side is
$e^{-2a}(\mathcal L J+(\dot k-\dot a)J)+\xi e^{-k}(\nabla^A J_A+\nabla^A a\, J_A)$
and the right is $\mathrm{tf}(C\exp(\cdots))$. Substitution yields
$$
\begin{aligned}
 \dot U_j&=Q_j-[Z-\mathcal D,U_j],\\
 \mathcal L Q_j&=L_j\xi U_j+\mathrm{tf}(CU_j)+\mathrm{tr}(ZU_j)Z/2+F_j,\\
 F_j&=f_j\left(\tfrac12\mathrm{tf}(CY^2)-\tfrac12\mathcal L[V,Y]
 -\dot k_1 V+\tfrac14\mathrm{tr}(VY)Z-L\xi k_1Y\right)\\
 &\quad+2a_j\,\mathrm{tf}(C)-((2+t)a_j-\dot a_j)Z
 -10s_1\xi Y\,\mathbf 1_{j=\ell}.
\end{aligned}
$$
The last sign follows from $L-(6+10s)=-10s_1\epsilon+O(\epsilon^2)$. Despite the pole in $Y$, every entry of $F_j$ is polynomial in $t,R$ and at most quadratic in $R$. These necessary projections determine the observable uniquely. They are not a substitute for the other field equations in an existence proof.

As an additional check [constraints.py](constraints.py) solves the radial Taylor recursion through $t^5$ in rationals, substitutes it into the unused radial Ricci row, reconstructs $k_{2j}$ from the angular trace and checks its derivative against the mixed equation. All four harmonics pass through this order.

## Horizon data and physical amplitude

At $t=0$ the derivative vanishes. The resulting 18-dimensional system is invertible outside $j=4$. At $j=4$ its left kernel is one-dimensional and annihilates the forcing exactly for
$$
 s_1=1134/3575 .
$$
The independent first-order variation of $G_0=s/c$ gives the same value. Fix the free amplitude at second order by $(U_4(0))_{22}=0$. There are no positive integer indicial roots in any of the four systems, checked by rational polynomial factorization. Thus smooth horizon data leave no further freedom, since a flat solution also vanishes by Grönwall in $\log y$.

For an independent check, use [the horizon expansion](../../physics_series.py) through $\tau^2$. At the horizon $Y(0)$ and all $U_j(0)$ are lower triangular and $Y_{22}(0)=-2$. The Schur complement giving the Hopf square $b$ then transforms by multiplication by the 22 entry of the triangular exponential. Hence
$$
 \log b=\mathrm{const}-2\epsilon P_4+\epsilon^2\sum_j (U_j(0))_{22}P_j .
$$
Here and below a latitude-independent term can depend on amplitude. The normalized horizon volume coordinate $v$ satisfies
$$
 v=\mu+\epsilon k_1(0)\int_{-1}^\mu P_4(z)\,dz+O(\epsilon^2).
$$
Indeed the area density is proportional to $\sqrt b\,e^k y^2(y+c)/D$ at the horizon, and the linear variations of $\sqrt b$ and $D$ cancel. By reflection the distinguished vector of [the section reconstruction](../../../GEOMETRY.md) is proportional to the Hopf generator. Thus $\log b$ is also the logarithm of $G(QG'/G)'+2G(1-G)$ evaluated at $v$, up to a constant. The coefficients in degrees $2,6,8$ of the $\tau^2$ term, multiplied by $105^2$, agree exactly with the radial answer $-20/27,1022/3267,1078/4563$. Degree four determines the conversion
$$
 \epsilon=\tau/105-\frac{256859}{3006003000}\tau^2+O(\tau^3).
$$

## Certified transfer to infinity

Adjoin $(1,R,R^2)$ to $(U_j,Q_j)$ using $\dot R=t^3/3-R$. The result is $\dot z=A(t)z$ with a rational polynomial matrix of degree at most six. The limiting matrix $A(1)$ has eigenvalues $1,0,-1,-2,-3$ with multiplicities $1,5,9,5,1$. Its growing eigenvector is the unit vector in slot $(U_j)_{12}$. Thus $(1-t)z$ tends to a multiple $p_j$ of this vector. Indeed, in $-\log(1-t)$ the rescaled equation has constant part $A(1)-I$ and an exponentially small remainder. Its semigroup is bounded, so Grönwall gives boundedness, the simple neutral projection converges, and the stable projection decays by variation of constants.

Solve the adjoint $\dot w=-A^T w$ from infinity with $w=(1-t)\widehat w$. In $r=1-t$ this gives
$$
 r(1-r)\widehat w'=(A(1-r)^T-(1-r)I)\widehat w .
$$
Take $\widehat w(0)$ to be the left eigenvector for $1$ normalized against the growing vector. The pairing is constant, so $p_j=\widehat w(1/2)^T z(1/2)/2$. The code balances the forward equation by a constant diagonal matrix and the adjoint by its inverse. Applying the same adjoint to the linear $j=4$ initial vector reproduces the known pole $-3s(s+1)(2s+1)c^2$.

For either equation let $v_m$ be the Taylor coefficient weighted by $2^{-m}$ and $A_i$ the corresponding polynomial blocks. Then
$$
 (mI-A_0)v_m=(m-1)v_{m-1}/2+\sum_{i=1}^6 2^{-i}A_i v_{m-i}.
$$
Arb solves through $N=280$ at 384 bits. For $m>N$ the infinity-norm bound on the ratio to the largest preceding six terms is
$$
 \frac{(m-1)/2+\sum_{i=1}^6 2^{-i}\|A_i\|_\infty}{m-\|A_0\|_\infty}<3/4 .
$$
The inequality is checked at $N+1$ in rationals and persists by linearity after clearing the positive denominator. Every block of six contracts by $3/4$, giving a tail bound of 18 times the last six-term maximum.

## From the pole to the boundary observable

Let $X=H_0^{-1}H-I$. The exact Schur identity reads
$\lambda_0^{-1}\lambda-I=X_{1:2,1:2}+X_{1:2,3}w_{\rm twist}^T$
with the **perturbed** twist. In the quadratic 12 entry the product with the first-order twist vanishes at infinity since $X_{13}^{(1)}=O(y^{-2})$ and the twist variation is $O(y)$. Also $(1-t)Y^2\to0$ by the explicit solution. Conjugating back by $S$ gives the limiting 12 entry $p_j/c$ at fixed reference $s$. In fact $(U_j)_{13}=o(y)$, and the remaining 22 entry is at most $O(y)$ before using symmetry. Undoing the time scaling therefore gives $-p_j/(c\sqrt e)$ for the corresponding $g_{T\psi}/x$ coefficient, with $e=2s^3(s+1)^2(1+2s)$.

For the [first-order source](../source_shape/) write
$$
 B_1=-\frac{3c(4s^2+5s+2)}{4s(s+1)},\quad
 J=3c\sqrt{\frac{1+2s}{2s}},\quad
 C_1=\frac{9c(2s+1)(3s+2)(5s+6)}{16s(s+1)(5s+2)(5s+3)} .
$$
At infinity the first variations of $b/x$, $g_{T\psi}/x$ and $u$ are $B_1P$, $JP$ and $-2C_1(1-\mu^2)P'$ respectively. To compare with a Fefferman–Graham chart, the angular quotient entries divided by $B=y^2(y+c)$ have finite limits, corrections of order $1/x$, and first possible logarithms at order $x^{-2}\log x$ by the radial equations. The polar gauge angular displacement therefore has the form $d_\infty+O(1/x)$ with derivative $O(x^{-2})$. Initially the mixed entry vanishes, so the radial displacement $-B d'$ is $O(x)$.

Apply the first angular change before the radial one. The first-order angular block then has pure trace for every radius, so changing its radial argument at second order introduces no trace-free part. The extra angular terms involving angular derivatives of the radial displacement are at most $O(x^2)$, from the $O(1)$ radial metric and $O(B/x^2)=O(x)$ mixed term. After division by $B$ these are $O(1/x)$ with derivative $O(x^{-2})$. The mixed entry induced at second order is again $O(x)$, so both displacement bounds persist. Thus the radial displacements have no finite effect through derivatives of the seed ratio $O(x^{-2})$ or of the first-order ratio, which is a limit plus $O(x^{-1})$. The first angular adjustment is included by using $u$.

Dividing by $b/x$, inverting the latitude and differentiating the moving first-order response gives
$$
 [q]_{\epsilon^2,j}=-\frac{p_j}{c\sqrt e}
 + f_j J\left(-B_1+C_1(2L-L_j)\right)
 +s_1 J'(s)\,\mathbf 1_{j=\ell}.
$$
Here $[(1-\mu^2)(P')^2]_j=(L-L_j/2)f_j$ by the spherical Laplacian product rule. The four coefficients per $\epsilon^2$ are approximately $276.0694233$, $92.4038251$, $-746.9910367$, $-530.1298378$. The conversion to $\tau$ gives the observable above.
