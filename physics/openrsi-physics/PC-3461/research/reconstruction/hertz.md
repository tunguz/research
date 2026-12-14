# A local metric reconstruction from the angular spectrum

We work on the [smooth non-Kerr throats](../../GEOMETRY.md), with the section denoted by $(B,\gamma)$ and the Einstein convention $\operatorname{Ric}(g)=\Lambda g$. This note constructs **actual solutions of the linearized vacuum Einstein equations**, starting from an angular eigentensor and a scalar wave. It also proves that a nonzero wave gives a nonzero perturbation modulo gauge. The proof uses the radial constraints, the angular Einstein equations and the Bianchi identity directly.

The two [interval-certified examples](../spectrum/README.md) fall within this construction. Their angular eigentensors exist by elliptic spectral theory. The fixed polynomials in the interval tests are *trial tensors*, so they cannot simply be substituted for exact eigenfunctions. No completeness claim for the reconstructed metric modes or choice of timelike boundary condition enters the proof.

## 1. Conventions and formula

Write $D$ for the section connection and $K=\partial_{\phi^1}$ for the rotation field. Here $K$ is a **vector**, unrelated to the scalar twist constant in the shooting problem. All raising, lowering and contractions of section indices use $\gamma$. In ingoing coordinates the background is

$$
g=G(2\,dv\,dr-r^2dv^2)+\gamma_{ij}\eta^i\eta^j,
\qquad \eta^i=dx^i+r K^i dv.
$$

The $x^i$ here denote all three section coordinates. From the static patch with radial coordinate $R>0$, time $T$ and angular term $d\phi^1+R\,dT$, take $r=R$, $v=T-1/R$ and $\phi^1_{\rm in}=\phi^1-\log R$. The ingoing chart itself is regular at $r=0$.

Let $U$ be a smooth, symmetric trace-free section tensor satisfying

$$
\mathcal L_K U=i\sigma U,\qquad
\mathcal O_K^{(2)}U=\lambda U.
$$

Here $\mathcal O_K^{(2)}$ means [Durkee and Reall (2.20)](https://arxiv.org/pdf/1012.4805#page=8) with **$+K$** in every occurrence of their signed vector, $L^2=G$, and $(k^I m_I)^2=\sigma^2$. The [Fourier code](../spectrum/fourier.py) uses $-K$. On these sections the isometry $\iota$ reversing both angles preserves $G$ and conjugates those two operators. Set $U=\iota^*Y_{\rm DR}$, or take its complex conjugate to keep the original Fourier labels. With the latter choice $\sigma$ is the Fourier code's $p_1$. For the two certified modes $\sigma=0$, including the mode with labels $(2,-2)$. That mode varies around the torus even though it is invariant along $K$.

Define the constants and radial operators

$$
c_d=\lambda+\sigma^2-d(d-1)+(1-2d)i\sigma,\qquad
L_d=2\partial_v\partial_r+r^2\partial_r^2+
2(1-d-i\sigma)r\partial_r-c_d,
$$
$$
B_d=2\partial_v+r^2\partial_r+2(1-d-i\sigma)r.
$$

We require $c_1,c_2,c_3,c_4\ne0$. This holds for every real $\lambda<-1/4$ and real $\sigma$. Let $f$ solve $L_0 f=0$ and put

$$
F=B_1 f/c_1,\qquad J=B_2 F/c_2.
$$

The identities $\partial_r B_d=L_{d-1}+c_d$ and $B_d\partial_r=L_d+c_d$ give $F_r=f$, $J_r=F$, $L_1F=L_2J=0$. In particular for $\sigma=0$ the equation for $f$ is the ordinary massive AdS₂ equation with mass squared $\lambda$, and

$$
 F=(2f_v+r^2 f_r)/\lambda,\qquad
 J=(2F_v+r^2 f-2rF)/(\lambda-2).
$$

The angular coefficients of the reconstruction are

$$
Y=G U,\qquad C_i=K^jY_{ij},\qquad
Z_i=C_i+G D^j Y_{ij},\qquad W_i=C_i-(D^jG)Y_{ij},
$$
$$
M=K^i Z_i+D^i(G Z_i)+G D^i W_i .
$$

Then the metric perturbation is

$$
\boxed{\delta g=fY_{ij}\eta^i\eta^j-2FZ_i\,dv\,\eta^i+JM\,dv^2.} \tag{1}
$$

Products of distinct one-forms in a line element are symmetrized. Equivalently the $vi$ entry is $rf C_i-F Z_i$, and the $vv$ entry is $r^2 f K^i C_i-2r F K^i Z_i+JM$. The $r\mu$ entries and the trace vanish. Take real or imaginary parts for real perturbations. The formula is tensorial on the section and uses no division by a collapsing circle's radius. The vector $K$ extends smoothly over the axes. Consequently a smooth scalar wave in the ingoing chart gives a smooth reconstructed perturbation across the future horizon and both axes. On a quotient one must in addition retain only angular tensors invariant under the deck group.

**Past horizon.** The same formula has a regular outgoing representation. Let $u=v+2/r$, $\phi^1_{\rm out}=\phi^1_{\rm in}+2\log r$. Then $\eta$ has the same form in outgoing variables and $dv=du+2dr/r^2$. The angular translation contributes $r^{-2i\sigma}$, so define $f_{\rm out}=r^{-2i\sigma}f$ and similarly for $F,J$, with the variables transformed. At fixed $u$, the radial ladder gives

$$
F_{\rm out}=\frac{r^2}{c_1}\partial_r f_{\rm out},\qquad
J_{\rm out}=\frac{r^4}{c_1c_2}\partial_r^2 f_{\rm out}.
$$

Indeed $r^{-2i\sigma} B_d r^{2i\sigma}$ in these variables is $r^2\partial_r+2(1-d)r$. Thus the powers of $r$ cancel every apparent pole from $dv$. Smoothness of $f_{\rm out}$ in the outgoing chart suffices for smoothness of the metric perturbation across the past horizon. For $\sigma=0$ this requires only the ordinary outgoing regularity of the same scalar wave.

## 2. Radial constraints

Use the genuine Gaussian null coordinate $\rho=Gr$. The metric becomes

$$
g=2dv\,d\rho+\rho^2\mathcal F\,dv^2+2\rho h_i\,dv\,dx^i+\gamma_{ij}dx^i dx^j,
\quad h=(K^\flat-dG)/G,\quad
\mathcal F=|K|^2/G^2-1/G.
$$

The [horizon equations](../../GEOMETRY.md) give $\mathcal F=|h|^2/2-D\cdot h/2+\Lambda$. Put $b=|h|^2-\mathcal F$. Denote the perturbation components in these coordinates by $H_{ij},A_i,N$ in the $ij,vi,vv$ slots. A prime means $\partial_\rho$ and a dot means $\partial_v$. Section derivatives in this chart hold $\rho$ fixed.

For a metric $2dv\,d\rho+\beta\,dv^2+2a_i\,dv\,dx^i+q_{ij}dx^i dx^j$ the inverse has $g^{v\rho}=1$, $g^{\rho i}=-a^i$, $g^{\rho\rho}=|a|_q^2-\beta$, $g^{ij}=q^{ij}$, with other entries zero. The radial Christoffels are

$$
\Gamma^\rho_{\rho i}=(a'_i-a^k q'_{ik})/2,\quad
\Gamma^\rho_{\rho v}=(\beta'-a^k a'_k)/2,\quad
\Gamma^i_{\rho j}=q^{ik}q'_{jk}/2,\quad
\Gamma^i_{\rho v}=q^{ik}a'_k/2 .
$$

Vary $(q,a,\beta)$ by $(H,A,N)$ at $(\gamma,\rho h,\rho^2\mathcal F)$. The volume density has zero variation because $H$ is trace-free. Substituting into the Ricci tensor gives, for $E=\delta(\operatorname{Ric}-\Lambda g)$,

$$
E_{\rho\rho}=0,\qquad
2E_{\rho i}=(A'_i-\rho h^j H'_{ij})'+D^j H'_{ij},
$$
$$
2E_{\rho v}=(N'-h\cdot A-\rho h\cdot A'+\rho h^i h^j H_{ij})'
+D^i(A'_i-h^jH_{ij}).
$$

Choose primitives $I=GF Y$, $P=G^2JY$, so $I'=H=fY$, $P'=I$. Direct integrations giving zero residual are

$$
A_i=\rho h^j H_{ij}-h^j I_{ij}-D^j I_{ij},\qquad
A'_i=\rho h^j H'_{ij}-D^jH_{ij},
$$
$$
N=\rho h\cdot A-\rho h^i h^j I_{ij}+h^i h^jP_{ij}
-D^i\!\left(\rho h^j I_{ij}-D^j P_{ij}-3h^jP_{ij}\right).
$$

In the last line, the derivative in $\rho$ of the parenthesis is $A_i-h^j I_{ij}$. Substituting $D_i r=-rD_i\log G$ at fixed $\rho$ recovers precisely the $vi,vv$ entries of (1). This choice fixes the freedom to add radial integration functions.

## 3. Angular equations

Let $S$ mean symmetrization on the two free indices, including the factor $1/2$, and write $\mathcal C(H)^k{}_{ij}=(D_i H_j{}^k+D_j H_i{}^k-D^kH_{ij})/2$. The angular connection components before variation are

$$
\Gamma^v_{ij}=-q'_{ij}/2,\quad
\Gamma^k_{ij}=\Gamma(q)^k_{ij}+a^k q'_{ij}/2,\quad
\Gamma^\rho_{ij}=D^q_{(i}a_{j)}-\dot q_{ij}/2-(|a|_q^2-\beta)q'_{ij}/2 .
$$

Also $\Gamma^v_{iv}=-a'_i/2$ and $2\Gamma^k_{iv}=q^{kl}(\dot q_{il}+(da)_{il})+a^k a'_i$. These give

$$
\begin{aligned}
E_{ij}={}&\delta\operatorname{Ric}_\gamma(H)_{ij}-\Lambda H_{ij}-\dot H'_{ij}
 +\tfrac12 D_k(\rho h^kH'_{ij})
 -\tfrac12(\rho^2 b H'_{ij})'\\
 &+D_{(i}A'_{j)}-h_{(i}A'_{j)}
 -h_k\mathcal C(H+\rho H')^k{}_{ij}\\
 &+\rho H'^k{}_{(i}\left(h_{j)}h_k-D_kh_{j)}\right).
\end{aligned}
$$

Use $\delta\operatorname{Ric}_\gamma(H)=-D^2H/2+S(\operatorname{Ric}_\gamma H)-\operatorname{Rm}_\gamma(H)+S(D\operatorname{div} H)$ for trace-free $H$, with $\operatorname{Rm}_\gamma(H)_{ij}=R_{ikjl}H^{kl}$. Substitution of $A'$ cancels $S(D\operatorname{div}H)$.

For the terms without time derivatives use $H=\rho^p T$. This is just polynomial bookkeeping for the Euler operator $\rho\partial_\rho$. The resulting identity is

$$
\frac{E+\dot H'}{\rho^p}
=\mathcal T_h T+(p-1)\left(h^k D_kT+S[(dh)T]\right)
-\tfrac12(p-1)\left((p+2)b-D\cdot h\right)T . \tag{2}
$$

Here $E$ in (2) means the angular entries only. The operator $\mathcal T_h$ is the [trace-free transverse operator](../spectrum/transverse.md#1-comparison-of-operators) of [Li and Lucietti, (22)–(23)](https://arxiv.org/pdf/1509.03469#page=9). In the index convention of this note it is

$$
\mathcal T_h T=-\tfrac12D^2T+S(\operatorname{Ric}_\gamma T)-\operatorname{Rm}_\gamma(T)
 +\tfrac32 h\cdot DT-\tfrac12|h|^2T
 +S\!\left[h_iD^kT_{jk}-h^kD_iT_{jk}+(dh)_{ik}T^k{}_j\right].
$$

Set $u=d\log G$, $T=G^{1-p}U$. The radial rescaling produces

$$
\frac{E+\dot H'}{r^p}
=G\mathcal T_h U+(p-1)i\sigma U-\tfrac12(p-1)(p+2)U .
$$

Indeed $h+u=K^\flat/G$, $D\cdot(h+u)=0$, $h\cdot u=-|u|^2$, $b-|u|^2=1/G$ and $dh=dK^\flat/G+h\wedge u$. Differentiating the power of $G$ in (2) combines all the extra first-derivative and antisymmetric terms to $(p-1)\mathcal L_K U$, using $K$ Killing.

The [operator identity](../spectrum/transverse.md#1-comparison-of-operators) extends immediately from $\mathcal L_K U=0$ to

$$
\mathcal O_K^{(2)}U=2U+2G\mathcal T_hU-3i\sigma U-\sigma^2 U.
$$

The extra terms come respectively from $K\cdot DU=i\sigma U-S[(dK^\flat)U]$ and the explicit Fourier potential. No invariance under the other circle is used. Thus replacing $p$ by $r\partial_r$ and restoring the mixed derivative gives the pointwise equality

$$
2E_{ij}=f(\mathcal O_K^{(2)}U-\lambda U)_{ij}-(L_0 f)U_{ij}. \tag{3}
$$

Both terms vanish. The calculation with powers proves (3) for arbitrary smooth waves since the spatial expression is a differential polynomial of degree at most two in $r\partial_r$, evaluated on arbitrary powers at $r>0$. Regularity extends the identity to $r=0$.

## 4. Remaining Einstein equations

The only remaining components are $E_{vi},E_{vv}$, so the spacetime trace vanishes. The linearized contracted Bianchi identity is now $\nabla^\mu E_{\mu\nu}=0$. In Gaussian null coordinates $\partial_\rho E_{vi}=0$, followed, once $E_{vi}=0$, by $\partial_\rho E_{vv}=0$. For instance use the mixed tensor divergence formula with volume density $\sqrt{\det\gamma}$, $E^\rho{}_i=E_{vi}$, and $E^{\alpha\beta}\partial_i g_{\alpha\beta}=0$ because only raised $\rho\rho,\rho j$ entries can remain.

To rule out radial integration constants, define $P_3=B_3 J$ and $P_4=B_4 P_3$. Then

$$
\partial_r P_3=c_3 J,\qquad L_3 P_3=0,\qquad
\partial_r P_4=c_4 P_3.
$$

Every local residual obtained from (1) has at most two $v$ derivatives of $J$ since $F=J_r$, $f=J_{rr}$. Using $L_2J=0$, it is a linear combination of $J,\partial_rJ,\ldots,\partial_r^mJ,P_3,P_4$ for some finite $m$, with smooth coefficients at $r>0$. These jets are freely prescribable at an interior point. Indeed the two pure $v$ derivatives are replaced triangularly by $P_3,P_4$, and the scalar characteristic initial-value problem permits arbitrary data on two intersecting null rays, agreeing at the intersection. Equivalently the equation recursively eliminates all mixed derivatives, and smooth Cauchy data on a spacelike segment realize the remaining finite jets. Any local solution $J$ is allowed since applying $\partial_r^2$ gives a solution $f$ of $L_0 f=0$, and $B_1,B_2$ recover $J$ from $f$.

If the radial derivative of such an expression vanishes for *every* local solution, the coefficient of the highest radial derivative first forces the coefficient of $\partial_r^m J$ to vanish. Descend to $J$ itself. The coefficients of $P_3,P_4$ then vanish in succession by $c_3c_4\ne0$. Apply this first to $E_{vi}$ and then to $E_{vv}$. This finishes the proof of all Einstein equations, without using falloff at either end.

## 5. Nontriviality and the role of the Hertz potential

If $\delta g=\mathcal L_\xi g$ preserves the radial gauge, then $\partial_\rho\xi^v=0$ and $\partial_\rho \xi^i=-D^i\xi^v$. Consequently $H_{ij}=(\mathcal L_{\xi^k}\gamma)_{ij}+2\rho h_{(i}D_{j)}\xi^v$ is affine in $\rho$. Our solution has $H''=G^{-1}f_{rr}U$. In the wave equation an affine $f=a(v)+r b(v)$ has $-\overline{c_2} b=0$ and $2b'-\overline{c_1} a=0$, so it vanishes for real $\lambda,\sigma$ in the stated range. Thus a nonzero solution in the stated spectral range cannot be pure gauge. Equivalently the perturbed curvature in the radial frame is $\delta C_{\rho i\rho j}=-H''_{ij}/2$. For $v$-independent separation powers in the ingoing patch one has $f=r^{i\sigma-1/2\pm\sqrt{1/4+\lambda}}$. These powers alone are singular at the horizon. Smooth evolution data are required for horizon regularity.

There is also an explicit gauge-invariant curvature test, valid under gauge changes that do not preserve the radial gauge. Use

$$
\Omega_{ij}=\delta C_{\rho i\rho j}
 -\tfrac12\delta g_{\rho\rho}(C_{vi\rho j}+C_{\rho ivj}).
$$

The background has $C_{\rho i\rho j}=C_{\rho ikj}=C_{\rho v\rho j}=0$. Indeed the corresponding Riemann components vanish by the Gaussian Christoffels above, and the constant-curvature subtraction vanishes there too. Under arbitrary $\delta g\mapsto\delta g+\mathcal L_\xi g$ the only surviving terms of $(\mathcal L_\xi C)_{\rho i\rho j}$ are $(\partial_\rho\xi^v)(C_{vi\rho j}+C_{\rho ivj})$. These cancel the change from $\delta g_{\rho\rho}$. In (1) we have $\Omega_{ij}=-f_{rr}U_{ij}/(2G)$, since $R_{\rho i\rho j}=-q''_{ij}/2+q'_{ik}q^{kl}q'_{lj}/4$ and the metric solves the linearized Einstein equation. This component of the perturbed Weyl tensor diagnoses local growth in a gauge-invariant way.

For $\sigma=0$ the scalar $J=r^2\psi$ converts $L_2J=0$ into [Hollands and Ishibashi (75)](https://arxiv.org/pdf/1408.0801#page=23) in static coordinates, with $+4\partial_T\psi/R$. This explains the Hertz-potential interpretation. The map (1) was obtained independently of their printed angular operator and metric formulas.

**A convention check with physical consequences.** Reading [Godazgar (3.43)](https://arxiv.org/pdf/1110.5779#page=13) and [Hollands and Ishibashi (57)](https://arxiv.org/pdf/1408.0801#page=20) literally in a flat parallel null frame gives an apparent missing double divergence in the $vv$ component. In flat space $2dv\,d\rho+\delta_{ij}dx^idx^j$ with $\ell=\partial_\rho$, take the trace-free wave $\Pi=e^{i(\rho+x^1-v/2)}\operatorname{diag}(1,-1,0)$. The flat scalar wave equation holds componentwise. With $H=-\Pi''$, $A_i=\partial^j\Pi'_{ij}$ and $N=0$, the radial constraint gives $2E_{\rho v}=\partial_\rho^2\partial^i\partial^j\Pi_{ij}\ne0$. It is cancelled by $N=-\partial^i\partial^j\Pi_{ij}$. This simple check is why (1) retains an explicit second divergence and why we have checked the Einstein equations directly. No statement about other results in those papers is needed here.

The construction is local in spacetime and respects smoothness, symmetry and support for admissible initial waves by finite differentiation. The [symbolic checks](hertz_check.py) test the reductions, and the [coordinate-space residual calculation](einstein.py) is a separate check. Timelike boundary conditions, canonical energy, and the existence or stability of an asymptotically AdS exterior are separate questions.
