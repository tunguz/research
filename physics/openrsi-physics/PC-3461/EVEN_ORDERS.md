# The angular constant at every even-order AdS resonance

**Theorem.** Fix any even \(n\ge0\). At the homogeneous resonance of order \(n\), the angular constant \(K\) on the additional two-parameter family has a **negative definite Hessian**. Thus at \(K=K_n\) the seed is isolated in the fixed-order graph with the resonances adjoined. For \(K\) sufficiently close below \(K_n\) a whole component of that graph is a circle. Its two affine vertices cut it into two non-affine arcs exchanged by reflection. No part of this local family lies above \(K_n\).

In particular, upon removing the affine locus at the critical level \(K_n\), **all remaining components of order \(n\) are compact** for even \(n\). The result makes no claim that there are no other components, or that the global supremum \(M_n\) equals \(K_n\).

We use [the local bifurcation theorem](BIFURCATION.md), [the logarithmic equations](MATCHING.md) and [the topology of the compactified graphs](BRANCH_TOPOLOGY.md). The proof below reduces all orders to seven fixed-size polynomial sign certificates in [verify_even_orders.py](verify_even_orders.py). The largest degree in the two-variable tests is 20. No cutoff or extrapolation in \(n\) enters the proof. A separate check compares the resulting coefficients to the [direct low-order computation](verify_ads_branches.py).

## Coordinates on the additional family

Use \(\Lambda=-1,\ c=1,\ -1\le x\le1\), and put
\[
 l=n+3,\qquad \lambda=l(l+1),\qquad A=1-x^2,\qquad
 b=\frac{10}{3\lambda-8},\qquad m=\frac{\lambda-6}{3\lambda-8}.
\]
Thus \(l\) is odd and at the seed \(G=m,\ Q=bA\). Write \(\alpha=2(1-m)\), \(\beta=2(1-2m)\). The homogeneous angular coefficient is \(P=m\alpha\), and \(K_n=m^3\alpha^2\beta\). Define
\[
 f=\log(G/m),\quad u=\log(G^2P/(m^3\alpha)),\quad
 k=\log(K/K_n),\quad \mathcal D v=-(Av')'.
\]
Denote by \(\mathcal I v\) the solution of \((\mathcal I v)''=v\) with zero endpoint values. In these variables the two angular sources \(P/G,K/(GP^2)\) are \(\alpha e^{u-3f},\beta e^{3f-2u+k}\). The equations used below are
\[
 \begin{aligned}
 Q&=bA+6m\mathcal I(e^f-1),\\
 u''&=-(u')^2+3u'f'-3(f')^2,\\
 b(\lambda-\mathcal D)f
   &=\alpha u+2m R(f)+\alpha R(u-3f)
       -6m\big[(\mathcal I(e^f-1)) f'\big]',\qquad R(v)=e^v-1-v .
 \end{aligned} \tag{1}
\]
For the second identity use the monotonicity formula in [MATCHING.md](MATCHING.md#1-logarithmic-variables-and-necessary-bounds). The weight is proportional to \(\exp((2u-3f)/3)\), and the squared derivative on the right is \((u'-3f')^2\). The last identity follows from the first log equation and \(2m-3\alpha=-b\lambda\).

Write \(\langle v\rangle=\frac12\int_{-1}^1v(x)\,dx\). Let \(P_d\) with an integer subscript denote the ordinary Legendre polynomial, normalized by \(P_d(1)=1\). Write \(p=P_l,\ w=\langle p^2\rangle=1/(2l+1)\). We take the coefficients of \(x\) and \(p\) in the Legendre expansion of \(f\) as coordinates on the additional family.

To justify this choice, linearizing (1) gives \(u_1\) affine and \(f_1=C+a x+h p\) by the simple Legendre spectrum. Its constant term gives \(u_1=(b\lambda/\alpha)C+e_2 a x\), where \(e_2=b(\lambda-2)/\alpha\). The affine resonance curve has nonzero \(a\)-derivative in the slope direction and \(h=0\). The transverse amplitude \(W(-1)=G'''(-1)/G(-1)\) has first variation \(h p'''(-1)\), with \(p'''(-1)\ne0\). Thus these two coefficients are independent.

In fact \(C=0\). Along a transverse direction \(h\ne0\), the order-two part of \(u''\) is even, so the order-two part of \(u\) is even up to a linear function, orthogonal to \(p\). Test the order-two part of the last equation in (1) against \(p\). The purely odd first variations produce even quadratic terms. Only the constant times the \(p\) direction contributes, since a term proportional to \(x\) is orthogonal to \(p\). Here \(\mathcal I1=-A/2\) and \(\langle A(p')^2\rangle=\lambda w\). The result is
\[
 0=(2m-3b\lambda+9\alpha-3m\lambda)Chw=(6-\lambda)Chw.
\]
This proves the claim by continuity also for \(h=0\). Reflection on the additional family negates both chosen coordinates, since \(x,p\) are odd, and preserves \(K\). It preserves the family by local completeness off the affine curve and by closure on that curve. In particular \(k\) is stationary at the seed.

On an arbitrary line with transverse coefficient \(\eta\) and first coefficient \(t\eta\), expand
\[
 f=\eta Y+\eta^2 F+\eta^3 F_3+\cdots,\quad
 u=\eta Z+\eta^2 U+\eta^3 U_3+\cdots,\quad
 k=\eta^2 k_2(t)+O(\eta^3),
 \qquad Y=p+t x,\quad Z=e_2 t x .
\]
Thus \(F,U\) are even. A quadratic form on the full tangent plane is determined by these directions and its pure slope coefficient is the coefficient of \(t^2\). It suffices to prove \(k_2(t)<0\) for all real \(t\) and negativity of that leading coefficient.

## A Legendre product identity

The polynomial index \(d\) has eigenvalue \(\mu_d=d(d+1)\). In formulas with eigenvalue subscripts write \(Z_{\mu_d}=P_d\), so \(Z_2=x,\ Z_\lambda=p\). This notation for polynomials with subscripts is distinct from the first variation \(Z\) above. For eigenvalues \(d_0,i,j\) set
\[
 S(d_0;i,j)=
 \begin{cases}
 -(i+j-d_0)/(4(1+d_0)),&d_0=0,2,\\
 [d_0(i+j)-(i-j)^2]/[2d_0(d_0-2)],&d_0>2 .
 \end{cases}
\]
The following identity holds even when the triple moment vanishes.
\[
 \langle(\mathcal I Z_{d_0})Z_i'Z_j'\rangle
 =S(d_0;i,j)\langle Z_{d_0}Z_iZ_j\rangle. \tag{2}
\]
Indeed \(\mathcal D(Z_i Z_j)=(i+j)Z_i Z_j-2A Z_i' Z_j'\). For degrees zero and one use \(\mathcal I Z_{d_0}=-A Z_{d_0}/(2(1+d_0))\) and self-adjointness. For the other degrees the Legendre equation gives
\[
 \mathcal I Z_{d_0}=\frac{A^2 Z_{d_0}''}{d_0(d_0-2)},\qquad
 (A^2 Z_i'Z_j')''=2ij Z_i Z_j-(i+j)A Z_i' Z_j'.
\]
Integrate by parts twice using the double zeros of \(A^2\), then apply the product identity for \(\mathcal D\). This proves (2). In particular no division by a triple moment is involved.

## Elimination of the second variations

In this section \(i,j,s\) range over the eigenvalues \(2,\lambda\). Write \(y_2=t,\ y_\lambda=1,\ e_\lambda=0\) with \(e_2\) as above, and \(r_i=e_i-3\). Thus \(Y=\sum y_i Z_i\), \(Z=\sum e_i y_i Z_i\). Let \(M=\langle F\rangle\) and put
\[
 B=3-\frac{4m}{\alpha}-\frac{4m}{\beta}
   =\frac{25\lambda}{(\lambda-1)(\lambda+4)},\qquad
 V_i=(B-3)/2-r_i^2-(3-2e_i)^2/2 .
\]
The two mean identities of [MATCHING.md](MATCHING.md#1-logarithmic-variables-and-necessary-bounds) give
\[
 k_2(t)=B M+V_\lambda w+V_2 t^2/3. \tag{3}
\]
For clarity, the order-two changes in the means of the two sources are \(-2m(M+\langle Y^2\rangle/2)\) and \(-4m(M+\langle Y^2\rangle/2)\), respectively. Take twice the first divided by \(\alpha\) plus the second divided by \(\beta\). Expanding their exponentials gives \(k_2-3M+\langle(Z-3Y)^2\rangle+\frac12\langle(3Y-2Z)^2\rangle\), proving (3).

For even \(d=0,2,\ldots,2l\) use \(\mu=\mu_d\) and define
\[
 \begin{aligned}
 D_{\mu ij}&=m+\alpha r_i r_j/2+3m\{S(i;j,\mu)+S(j;i,\mu)\},\\
 U_{\mu ij}&=[-e_i e_j+3(e_i+e_j)/2-3]S(\mu;i,j),\qquad &&\mu>0,\\
 F_{\mu ij}&=(\alpha U_{\mu ij}+D_{\mu ij})/[b(\lambda-\mu)],&&\mu>0,\\
 U_{0ij}&=-D_{0ij}/\alpha,\qquad F_{0ij}=0 .
 \end{aligned}
\]
Then
\[
 \binom{U}{F}
 = M\binom{b\lambda/\alpha}{1}
 +\sum_{d,i,j}(2d+1)y_i y_j\langle P_d Z_i Z_j\rangle
       P_d\binom{U_{\mu ij}}{F_{\mu ij}}. \tag{4}
\]
For \(U\) at \(d\ge2\) test \(U''=-(Z')^2+3Z'Y'-3(Y')^2\) against \(\mathcal I P_d\), which has double zeros. Use (2) and symmetrize in the ordered indices \(i,j\). For \(F\) test the order-two part of (1) against \(P_d\). The derivative term contributes \(6m\langle P_d'(\mathcal I Y)Y'\rangle\), explaining the last two terms in \(D_{\mu ij}\). Degree zero gives the constant term in \(U\) once \(M\) is specified. The even degrees never encounter the odd kernel degree \(l\), and degrees \(d>2l\) vanish by polynomial orthogonality. This proves (4) for the actual smooth variations.

To find \(M\), project the cubic part of (1) onto \(p\). With \(T_1=Z-3Y\) the equation is
\[
 \begin{aligned}
 0={}&\langle p[\alpha U_3+2m YF+(m/3)Y^3+
             \alpha T_1(U-3F)+(\alpha/6)T_1^3]\rangle\\
 &+6m\langle p'[(\mathcal I Y)F'+(\mathcal I(F+Y^2/2))Y']\rangle .
 \end{aligned}
\]
Here \(\langle p U_3\rangle=\langle(\mathcal I p)U_3''\rangle\) and
\[
 U_3''=(3Y'-2Z')U'+(3Z'-6Y')F'.
\]
After applying (2), the multipliers of \(U,F\), and the purely cubic products, respectively, are
\[
 \begin{aligned}
 a_{\mu s}&=\alpha[(3-2e_s)S(\lambda;s,\mu)+r_s],\\
 c_{\mu s}&=\alpha(3e_s-6)S(\lambda;s,\mu)+2m-3\alpha r_s\\
 &\hspace{16mm}{}+6m[S(s;\lambda,\mu)+S(\mu;\lambda,s)],\\
 h_{\mu sij}&=m/3+\alpha r_s r_i r_j/6+3mS(\mu;\lambda,s).
 \end{aligned}
\]
The coefficient of \(M w\) is \(a_{0\lambda} b\lambda/\alpha+c_{0\lambda}=6-\lambda\), the same nonzero factor as before. Thus define the rational multiplier
\[
 T(\mu;s,i,j)=\frac{B}{\lambda-6}
       [a_{\mu s}U_{\mu ij}+c_{\mu s}F_{\mu ij}+h_{\mu sij}] .
\]
In (3) the term \(BM\) is exactly
\[
 \frac1w\sum_{d,s,i,j}(2d+1)y_s y_i y_j
 T(\mu_d;s,i,j)\langle p P_d Z_s\rangle\langle P_d Z_i Z_j\rangle. \tag{5}
\]
This also follows directly by inserting (4) in the cubic projection and expanding each product \(Z_i Z_j\) in the orthogonal polynomial basis.

## Bounding the quadratic form

Write \(k_2(t)=X t^2+Y_*t+Z_*\). There is no \(t^3\) term in (5), since \(x^2\) and \(xp\) have disjoint Legendre supports for \(l\ge5\). The theorem at \(l=3\) already follows from [the order-zero calculation](BRANCH_TOPOLOGY.md#the-local-maximum-at-order-zero). We assume \(l\ge5\) below.

Put
\[
 I_d=\langle p^2P_d\rangle,\quad \mu_\pm=(l\pm1)(l\pm1+1),\quad
 s_-=\frac{l^2}{(2l+1)(2l-1)},\quad
 s_+=\frac{(l+1)^2}{(2l+1)(2l+3)} .
\]
The recursion \((2l+1)xp=lP_{l-1}+(l+1)P_{l+1}\) shows that the squared norms of these two components of \(xp\), divided by \(w\), are \(s_-,s_+\). Since \(x^2\) has mean \(1/3\) and only one other degree, (3)–(5) give
\[
 \begin{aligned}
 X={}&[V_2+T(0;\lambda,2,2)]/3\\
 &+(s_-+s_+-1/3)T(6;\lambda,2,2)
  +2\sum_{\pm}s_\pm T(\mu_\pm;2,\lambda,2).
 \end{aligned} \tag{6}
\]
For the mixed coefficient define
\[
 H(\mu)=T(\mu;2,\lambda,\lambda)+2T(\mu;\lambda,\lambda,2),\qquad
 C=\frac{l}{2l+1}\left(H(\mu_-)+\frac{3l+1}{3l+2}H(\mu_+)\right).
\]
Then
\[
 Y_* = C I_{l-1}/w . \tag{7}
\]
Indeed the only possible degrees in the mixed term are \(l-1,l+1\). Integrating \(A p'p^2\) by parts and using \(A p'=l(P_{l-1}-xp)\) gives \(l I_{l-1}=(l+2/3)\langle xp^3\rangle\). By the recursion this is equivalent to
\((l+1)(3l+2)I_{l+1}=l(3l+1)I_{l-1}\), giving (7).

Finally set \(T_0=V_\lambda+T(0;\lambda,\lambda,\lambda)\) and \(T_d^*=T(\mu_d;\lambda,\lambda,\lambda)\) for even \(d\ge2\). The remaining coefficient is
\[
 Z_*=w T_0+\frac1w\sum_{d=2,4,\ldots,2l}(2d+1)I_d^2 T_d^*. \tag{8}
\]
The following fixed rational inequalities suffice, regardless of the number of terms:
\[
 X<-1,\qquad 0<C<2/l,\qquad T_0<-14,\qquad
 T_d^*<3/l\quad(2\le d\le2l,\ d\ \text{even}). \tag{9}
\]
We give the polynomial certificates below. To use them, \(|P_d|\le1\) on the interval. Indeed for \(d>0\) the derivative of \(P_d^2+A(P_d')^2/\mu_d\) is \(2x(P_d')^2/\mu_d\) and both endpoint values are one. Consequently \(|I_{l-1}|\le w\) and
\[
 \sum_{d=0,2,\ldots,2l}(2d+1) I_d^2=\langle p^4\rangle\le w.
\]
The equality uses the finite Legendre expansion of \(p^2\). It follows that
\[
 |Y_*|<2/l,\qquad Z_*<-\frac{14}{2l+1}+\frac3l\le-\frac3l .
\]
These estimates yield \(Y_*^2-4X Z_*<4/l^2-12/l<0\). The leading coefficient is strictly negative. This proves negative definiteness also in the pure slope direction. Since \(K=K_n e^k\) is stationary with \(K_n>0\), the sign is unchanged for \(K\).

## Fixed polynomial certificates

Here are reproducible arithmetic details for (9). Define the positive denominators
\[
 \begin{aligned}
 D_0&=3(\lambda-6)(\lambda-1)(\lambda+4)(3\lambda-8),\\
 D_X&=4(2l-1)(2l+3)(\lambda-1)^2(\lambda+4)(3\lambda-8),\\
 D_C&=4(\lambda-6)(3l+2)(\lambda-1)(\lambda+4)(3\lambda-8).
 \end{aligned}
\]
Use the definitions above, cancel rational factors and substitute \(\lambda=l(l+1),\ l=5+u\). Expanding in \(u\) gives the following integer coefficient checks. For example \(D_C C=15l(\lambda+14)(13\lambda^2+66\lambda-144)\).

| Polynomial | Nonzero coefficients | Smallest nonzero coefficient | Constant term |
|---|---:|---:|---:|
| \(D_0(-14-T_0)\) | 9 | 9 | 3508344 |
| \(D_X(-1-X)\) | 11 | 27 | 403579296 |
| \(D_C C\) | 8 | 195 | 44668800 |
| \(D_C(2-l C)\) | 10 | 72 | 40556928 |

For (8), put \(\mu=d(d+1)\). Use the signed factor
\[
 D=6\lambda(\lambda-6)(\lambda-2)^2(\lambda-1)(\lambda+4)
       (\lambda-\mu)(3\lambda-8)(\mu-2)^2 .
\]
The expression \(D(3-l\,T(\mu;\lambda,\lambda,\lambda))\) is a polynomial in \(\lambda,\mu,l\) when the formula for positive even \(d\) is used. Substitute \(\lambda=l(l+1),\ \mu=d(d+1)\), and in each row put \(l=u+v+3\). Multiply by the indicated sign of \(D\) before expanding.

| \(d\) | Sign | Nonzero coefficients | Smallest nonzero coefficient | Constant term |
|---|---:|---:|---:|---:|
| \(u+2\) | \(+1\) | 221 | 54 | 555088204800 |
| \(2u+v+6\) | \(-1\) | 230 | 108 | 100584239616000 |
| \(2u+v+4\) | \(-1\) | 230 | 108 | 10631297433600 |

These substitutions cover the required indices using \(u,v\ge0\). For \(2\le d<l\) take \(u=d-2,\ v=l-d-1\). For \(l+3\le d\le2l\) take \(u=d-l-3,\ v=2l-d\). For the remaining range \(l<d<l+3\) take \(u=d-l-1,\ v=2l-d-2\). The case \(d=l\) never occurs since \(d\) is even and \(l\) odd. In every row the positive constant term and absence of negative coefficients prove strict positivity throughout the nonnegative quadrant.

The script [verify_even_orders.py](verify_even_orders.py) constructs the rational multipliers from (2)–(5), checks the coefficient of \(Mw\), clears exactly the denominators given here, and tests the expanded integer polynomials. To run the certificates with SymPy installed use

~~~sh
python3 -B verify_even_orders.py
~~~

For a cross-check, the physical tangent \(G_1=p+t x\) is \(1/m\) times our log-coordinate tangent in the \(G\) variable. Its order-two coefficient of \(K\) is therefore \(K_n k_2(t)/m^2\). The script compares this expression at \(n=0,2,4,6\) to the independently obtained rational polynomials. The all-order conclusion uses the coefficient certificates, independently of those samples for \(l\ge5\).

## Topological consequence

On a sufficiently small disk in our two coordinates, the analytic Taylor expansion now gives a strictly negative outward radial derivative of \(K\) away from the center. The strictness is uniform over directions at any fixed small radius by negative definiteness. Levels just below \(K_n\) intersect every ray once, with continuous radius, and miss the boundary of the disk. This yields an entire circular component by local completeness and compactness in the initial data plane. The resonance curve is smooth through the center with the pure slope direction as its tangent, so it crosses each sufficiently close lower level twice, once on each side, by the strictly negative second derivative along the curve. The intervening non-affine arcs are exchanged by reflection because \(n\) is even.

At \(K=K_n\) the homogeneous profile is the only affine point in the compactified order-\(n\) graph by [the resonance parameter comparison](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant). It is isolated on this level, so deleting it leaves a compact graph. Every other component at this critical level is therefore compact, including after reflection.
