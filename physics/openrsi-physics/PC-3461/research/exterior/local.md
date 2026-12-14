# Stationary transverse derivatives on two non-Kerr throats

For a different parameter range, the [all-orders argument](local_seeds.md) gives formal extensions at almost every nearby non-affine point around the homogeneous seeds of orders 0, 1 and 4.

**Finite-order result.** On each of the [two certified even order-one solutions](../spectrum/audit.md) at $\tau=G''''(0)/G(0)=-6,4$, the stationary biaxial vacuum Einstein equations admit a unique Taylor expansion through transverse order **12** in the gauge below. Its first transverse derivative has positive expansion. There are nearby untrapped cuts on both sides of the horizon in the truncated metric, hence also in any smooth realization of these jets. The proof combines a finite-order Einstein recursion with an interval exclusion of angular resonances. The interval calculation excludes eigenfunctions of the full invariant operator, including high angular frequencies.

The result concerns finite Taylor data. Arbitrarily high resonances, convergence, global regularity and the asymptotic boundary condition remain separate problems. Even a convergent local solution could induce the wrong conformal geometry at infinity. The argument assumes stationarity and both rotations and is outside Lean.

## Gauge and Einstein recursion

Use $\operatorname{Ric}=-g$, the [section conventions](../../GEOMETRY.md) and the vector $K=\partial_{\phi^1}$, with $P=|K|^2$. Write $\mathcal K$ for the scalar twist constant. Consider

$$
 g_\epsilon=2\,dv\,d\rho+\rho^2 F(\epsilon\rho,x)dv^2+
  2\rho h_i(\epsilon\rho,x)dv\,dx^i+q_{ij}(\epsilon\rho,x)dx^i dx^j .
$$

The polynomials $q,h,F$ have coefficients $k_p,h_p,F_p$ of $(\epsilon\rho)^p$, with $k_0=\gamma$, $h_0=(K^\flat-dG)/G$, $F_0=P/G^2-1/G$. The assertion is equality of the Einstein coefficients through $\epsilon^{12}$, with smooth invariant coefficient fields over the entire compact section. The parameter $\epsilon$ implements the near-horizon scaling. The jets descend to free torus quotients.

Fix $\operatorname{tr}_\gamma k_1=1$. Under the horizon slicing freedom of [Li and Lucietti, (16), (24)–(29)](https://arxiv.org/pdf/1509.03469#page=11), the trace changes by
$$
 \Delta f-h_0\cdot Df=G^{-1}(Q f')', \qquad Q=(1-x^2)B .
$$
Here $D$ is the section connection, the prime differentiates in $x$, and $dV_\gamma$ has constant coordinate density. Integration from $-1$ and division by $Q$ give a smooth $f'$ at both axes for any prescribed change of zero $G$-weighted mean, since $Q$ has simple zeros. Thus a positive weighted mean permits the stated gauge after a constant rescaling of the transverse parameter. Only constant $f$ survives. The gauge invariant $\Theta=\frac12\int G\operatorname{tr}_\gamma k_1\,dV_\gamma$ is positive, so this first deformation cannot be pure slicing.

Let $E=\operatorname{Ric}+g$ and suppose lower orders vanish. At order $p>0$ the unknowns enter via the linearization at the throat plus a known, generally nonlinear source. By scaling, the $\rho\rho,\rho i,\rho v,ij,vi,vv$ components of this coefficient have respective powers $p-2,p-1,p,p,p+1,p+2$ of $\rho$.

1. The exact equation $E_{\rho\rho}=-\frac12\operatorname{tr}(q^{-1}\partial_\rho^2 q)+\frac14\operatorname{tr}((q^{-1}\partial_\rho q)^2)$ vanishes automatically at first order. Thereafter it fixes the trace of $k_p$ with coefficient $-p(p-1)/2$.
2. Given $k_p$, the $\rho i$ equations determine $h_p$ and then the $\rho v$ equation determines $F_p$. The respective leading factors are $p(p+1)/2$ and $(p+1)(p+2)/2$ from the radial Christoffels in [metric reconstruction, §2](../reconstruction/hertz.md#2-radial-constraints). The known trace terms go into the source.
3. Vary the trace-free part of $k_p$ by $G^{1-p}U$ and include the corresponding changes to $h_p,F_p$ from step 2. The [angular identity, equations (2)–(3)](../reconstruction/hertz.md#3-angular-equations) with $\mathcal L_K U=0$ gives
$$
 2\delta E_{ij}=\rho^p G^{-p}
   [(\mathcal O_K^{(2)}-p(p+1))U]_{ij}.
$$
   This uses the power calculation directly, with $r=\rho/G$. It requires no division by any of the wave reconstruction constants $c_d$. The operator is [Durkee and Reall (2.20)](https://arxiv.org/pdf/1012.4805#page=8) in the $+K$ convention, conjugate by reversal of both angles to the $-K$ convention. It is elliptic and self-adjoint in $G^2dV_\gamma$ on symmetric trace-free tensors. The invariant restriction has compact resolvent since the torus commutes with the operator. The exclusion below gives a unique solution to the trace-free angular equation at each of these orders, smooth by elliptic regularity.
4. At this order the contracted Bianchi identity uses the background connection only, as all lower residuals vanish. Its $\rho$ component gives $\partial_\rho\operatorname{tr}_g E=0$. Indeed $E^\mu{}_\rho=0$, $E^{v\mu}=0$ and $\partial_\rho\gamma=0$ eliminate all terms in the mixed tensor divergence. The trace has positive power $p$, so it vanishes. Once $E_{ij}=0$, the same identity gives successively $\partial_\rho E_{vi}=0$ and $\partial_\rho E_{vv}=0$. Again the powers are positive.

This proves the induction without needing numerical values of the higher-order source terms.

## Signs of the two null expansions

Set $\epsilon=1$. On the cuts $v=\mathrm{const}$, $\rho=R(x,r)=G(r+r^2 b(x))$ use the null normals $\ell=\partial_\rho$ and $n$ with $n^v=1$, hence $\ell\cdot n=1$. For $b=0$ these are the boosted cuts of [Li and Lucietti (38)–(42)](https://arxiv.org/pdf/1509.03469#page=13), with a rescaled transverse normal. Write $a_i=R h_i+\partial_i R$ and evaluate the coefficients on the graph. Orthogonality gives $n^i=-q^{ij}a_j$ and nullity gives $n^\rho-n^i\partial_iR=(|a|_q^2-R^2 F)/2$. Taking the trace of the induced metric variations gives
$$
 \theta_\ell=\tfrac12\operatorname{tr}(q^{-1}\partial_\rho q),\qquad
 \theta_n=\tfrac12(|a|_q^2-R^2 F)\theta_\ell-\operatorname{div}_{q(R)}(q^{-1}a).
$$
The divergence differentiates along the graph. At small $r$,
$$
 q^{-1}a=rK+r^2(w+bK+G Db)+O(r^3),\qquad
 w^i=G^2 h_1^i-G k_1{}^i{}_j K^j .
$$
The volume correction is $1+rG/2+O(r^2)$, constant along $K$. Consequently $\theta_\ell=\tfrac12+O(r)$ and
$$
 \theta_n=r^2\left(G/4-D_i w^i-D_i(GD^i b)\right)+O(r^3).
$$
The coefficient for $b=0$ has strictly positive section average $\langle G\rangle/4$. Take $b$ solving $D_i(GD^i b)=G/4-D_iw^i-\langle G\rangle/4$. The equation again reduces to $(Qb')'$ with zero-integral source, so the cuts are smooth and ordered near zero. This proves the claimed signs uniformly for small nonzero $r$ on either side. The quadratic correction allows non-affinely spaced cuts. Positivity for the specific affine foliation $b=0$ is tested numerically below.

## Excluding a resonant eigenfunction

Put $X=GU$, $H=G\mathcal O_K^{(2)}G^{-1}$, now self-adjoint for ordinary $dx$ and the pointwise tensor inner product. Use the [transverse frame](../spectrum/transverse.md#2-smooth-frame-implementation) indexed from zero,
$$
 e^0=dx/u,\quad e^1=u\,d\phi^2/\sqrt P,\quad
 e^2=\sqrt P(d\phi^1+\omega d\phi^2),\quad
 u=\sqrt A,\quad A=(1-x^2)B/G,\quad GP^2\omega'=\sqrt{\mathcal K}.
$$
Write $a=uP'/(2P)$, $v=A'/(2u)-a$, $t=\sqrt{\mathcal K}/(2GP)$. The connection matrices $\Omega_i$ are skew with lower entries $(10,20,21)$ respectively $(0,0,-t),(v,t,0),(t,a,0)$. Thus $D_iX=\delta_{i0}uX'+[\Omega_i,X]$ and
$$
 \Delta X=A X''+A'X'+2u[\Omega_0,X']+u[\Omega_0',X]
 +(a+v)[\Omega_0,X]+\sum_i[\Omega_i,[\Omega_i,X]].
$$
Use $W=K^\flat-dG$ and the horizon identity
$$
 R=G\operatorname{Ric}_\gamma=\frac{K^\flat\otimes K^\flat-dG\otimes dG}{2G}
 +D^2G-G\gamma .
$$
Here $D^2G$ denotes the Hessian. Substituting $U=X/G$ in [the angular operator](../spectrum/weyl.md#the-operator-and-frame), using the three-dimensional curvature identity and $\Delta G=P/G-2+2G$, gives the symmetric trace-free projection of
$$
 (H X)_{ij}=-G\Delta X_{ij}-D G\cdot DX_{ij}
 +V X_{ij}+\big[(6R-dK^\flat)X\big]_{ij}
 +2W_i D^k X_{kj}-2W^k D_iX_{kj},
 \qquad V=2-\frac{3P}{2G}+3G+\frac{|dG|^2}{2G}.
$$
In particular $dK^\flat$ has upper entries $(01,02,12)=2\sqrt P(t,a,0)$.

### A priori tail bound

The interval checker bounds on the entire real interval
$$
 B>0.18,\quad |W|^2/G<2,\quad |R|_{\mathrm F}<1,\quad
 4G\left(3t^2+a^2+\left(v+\frac{x\sqrt{B/G}}{\sqrt{1-x^2}}\right)^2\right)<4 .
$$
In the last expression the singular terms cancel before evaluation. It follows also that $V>-1$.

Suppose $HX=\mu X$ with $\mu=p(p+1)$ and choose $X$ real of unit norm. Put $e^2=\int G|DX|^2dx$. The first two differential terms give $e^2$ by integration by parts. The skew term has zero contraction, and the remaining potential contributes at least $-7$. For the first-order contraction with $X$, the coefficient of $D_i X$ is
$$
 (XW)\otimes e_i+e_i\otimes(XW)-(Xe_i)\otimes W-W\otimes (Xe_i).
$$
The sum of its squared norms over $i$ is $6|XW|^2+2|X|^2|W|^2\le 6|X|^2|W|^2$ since the square of any eigenvalue of a traceless symmetric $3\times3$ matrix is at most two thirds of its squared norm. Thus $\mu\ge e^2-\sqrt{12}e-7$ and $e\le\sqrt 3+\sqrt{\mu+10}$.

Replace the connection by the single skew entry $(\Omega_1)_{10}=-x\sqrt{B/G}/\sqrt{1-x^2}$ and its transpose partner. The weighted derivative norm increases by at most 2, by the last real bound and $|[\Omega,X]|\le2\|\Omega\|_{\rm op}|X|$. In this reference connection the five normalized tensor directions proportional to $\operatorname{diag}(-1,-1,2)$, the symmetric $02,12$ entries, $\operatorname{diag}(1,-1,0)$ and the symmetric $01$ entry have absolute rotation weights $s=0,1,1,2,2$. Use the orthonormal scalar basis in each direction
$$
 f_{js}=\sqrt{\frac{(2j+1)(j-s)!}{2(j+s)!}}\,(1-x^2)^{s/2}
 \frac{d^s P_j}{dx^s},\qquad j\ge s ,
$$
where $P_j$ is the Legendre polynomial. The powers give smooth invariant tensors at each polar axis, and completeness follows from polynomial density. For coefficient function $f$ the reference energy is
$$
 \int B\left((1-x^2)|f'|^2+\frac{s^2 x^2}{1-x^2}|f|^2\right)dx .
$$
Replacing $B$ by $0.18$ gives the lower bound diagonal in this basis with entries $0.18(j(j+1)-s^2)$ by the associated Legendre equation. Hence for projection $\Pi$ through $N=40$,
$$
 \|(1-\Pi)X\|^2\le
 \frac{(\sqrt3+\sqrt{\mu+10}+2)^2/0.18+4}{41\cdot42}.
$$

### Controlling the retained coefficients

For the retained orthonormal basis $B_i$ compute
$$
 C_{ij}=\langle HB_i,B_j\rangle,\qquad
 T_{ij}=\langle HB_i,HB_j\rangle,\qquad S=T-CC^\top .
$$
Then $S$ is the Gram matrix of $(1-\Pi)HB_i$. For $J=(C-\mu I)^{-1}$ the low coefficient vector is $-J(\langle (1-\Pi)HB_i,X\rangle)_i$, by self-adjointness. Applying Cauchy–Schwarz row by row yields
$$
 \|\Pi X\|^2\le\operatorname{tr}(JSJ^\top).
$$
The [interval calculation](local_certify.py) verifies invertibility and bounds this trace below $0.005$ for every target. The sum of both bounds is less than $0.898$ in every case, contradicting unit norm. The [24 rows](local_certificate.csv) record upper bounds rounded up at eight decimal places. No lower cutoff on the spectral gap of omitted modes has been assumed.

### Interval and integration details

The checker reruns the [224-bit background proof](../spectrum/audit_existence.py), including the twist enclosure, and repeats its midpoint construction. The correction to each power coefficient of $G$ has absolute value at most $10^{-17}(1.16)^{-j}$. On $|x|\le r$ with $r=1$ or $1.09$, the error in derivative $k$ is bounded by
$$
 e_k=10^{-17}k!/(1-r/1.16)^{k+1}.
$$
For $B$ use $3e_k$, since an even monomial $x^j$ in $G$ contributes $-6(1+x^2+\cdots+x^j)/((j+1)(j+2))$ to $B$. The checker uses
$P=Q'G'+QG''-Q(G')^2/G+2G(1-G)$ and $Q''=6G-2$. All subsequent ball operations use 130 bits. There are 512 closed real cells and 512 closed subarcs of the upper half of the Bernstein ellipse $z=(13\cos\theta+5i\sin\theta)/12$ of parameter $3/2$. Conjugation covers the lower half.

On the ellipse the code verifies $\operatorname{Re}G,\operatorname{Re}B,\operatorname{Re}P>0.1$, $|G|,|B|,|P|<1$ and $|G'|,|G''|,|B'|,|P'|<2$. The real-part minimum principle first for $G,B$ and then for $P$ excludes interior zeros. Each scalar Gram integrand is holomorphic inside the ellipse. Indeed the only remaining potential singularities arise from $\sqrt{1-z^2}$. Reversing its sign flips both coframe directions 0 and 1, preserving all contracted bilinear products. Thus only integer powers occur, and smoothness of the real tensor products removes any apparent poles at $\pm1$.

For clarity, a coarse complex norm estimate suffices. On the ellipse $5/12\le|\sqrt{1-z^2}|\le13/12$, $0.1<|u|<4$, $|A'|<300$, and each connection matrix and $\Omega_0'$ has norm below 5000. The displayed curvature formula gives $|R|<10^5$. The Legendre recurrence bounds $|P_j|$ by $4^{40}$ on disks of radius $0.1$ about the ellipse since $|z|<1.2$ there. Cauchy's estimate bounds derivatives through order four by $24\cdot10^4\cdot4^{40}$. The spin factor including normalization has modulus below 16, logarithmic derivative bounded by 13 and derivative of that logarithmic derivative bounded by 150. Thus each basis tensor's frame components and their first two derivatives have norm below $10^{34}$. The displayed formula for $H$ gives $|HB_i|<10^{46}$ and both Gram integrands are bounded by $10^{92}$.

Arb encloses the 352 Gauss–Legendre nodes and weights. The rule is positive and exact through degree 703. Chebyshev coefficients of each integrand are bounded by $2\cdot10^{92}(2/3)^j$ by Cauchy's estimate on the ellipse. Both integration and quadrature have norm 2, so the total truncation bound is $24\cdot10^{92}(2/3)^{704}<10^{-24}$. A ball of radius $10^{-24}$ is added to each matrix entry before inversion and multiplication.

## Reproduction and independent first-order check

Run in this directory with assertions enabled.

~~~sh
python3 -B local_certify.py
python3 -B local.py
~~~

The first command uses python-flint (tested with 0.6.0). The second uses NumPy and SciPy. The [numerical calculation](local.py) solves the [Li–Lucietti equation (20)–(23)](https://arxiv.org/pdf/1509.03469#page=9) directly for $k_1=\gamma/3+Y$ with trace-free $Y$. The term from $\gamma/3$ is $h_0\otimes h_0/2-|h_0|^2\gamma/6$. It then recovers $h_1,F_1$, differentiates the full spacetime metric and evaluates every linearized Einstein component at $\rho=1$ at 19 interior points, $-0.9\le x\le0.9$. At the homogeneous seed it also checks $(k_1)_{22}=-7/17$. [Sample fields](local.csv) use the orthonormal frame above and degree 40.

| $\tau$ | Estimated distance from target 2 to nearest mode | Max residual at degree 32 | Max residual at degree 40 | Sampled range of $\theta_n/r^2$ at $r=0$, $b=0$ |
|---:|---:|---:|---:|---:|
| $-6$ | 0.08035693 | $6.10\cdot10^{-10}$ | $3.51\cdot10^{-9}$ | 0.0440944 to 0.0799677 |
| $4$ | 0.09097944 | $3.92\cdot10^{-10}$ | $3.13\cdot10^{-9}$ | 0.0593133 to 0.0870835 |

The last column uses a degree-35 Chebyshev fit to $w^x$ on 64 points and samples $G/4-(w^x)'$ at 501 points including the axes. These floating-point results are diagnostic. The finite-order existence proof and the sign argument with adjusted cuts are independent of this table.
