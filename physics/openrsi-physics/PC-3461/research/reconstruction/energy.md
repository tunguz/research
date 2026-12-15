# Gravitational symplectic current and compact negative-energy data

Here the background, coordinates and reconstructed metric are those of [the local reconstruction](hertz.md). In this note $\sigma=0$ and $\lambda<-1/4$. The rotation field $K$ may annihilate a mode even if the individual torus generators do not. This includes both [certified examples](../spectrum/README.md). Choose a real nonzero angular tensor $Y$ by taking a real linear combination of a complex eigenmode and its conjugate. Use the same $Y$ for both radial solutions in a pairing.

## Reduction of the gravitational current

Let $p_i$ denote the metric perturbation reconstructed from $f_i$, where $i=1,2$. Use the Einstein symplectic current $w^\mu(p_1,p_2)$ of [Hollands and Ishibashi, (4)–(6)](https://arxiv.org/pdf/1408.0801#page=7), restoring $G_5$ and ordering the orientation as $dv\wedge dr\wedge dV_\gamma$. With the trace conditions already imposed, it reads

$$
16\pi G_5 w^\mu =
g^{\mu e} p_2^{fd}\nabla_d p_{1ef}
-\tfrac12 g^{\mu d}p_2^{ef}\nabla_d p_{1ef}
-(1\leftrightarrow 2).
$$

Use $g_2=2dv\,dr-r^2dv^2$ and write $D^a$ for its raised gradient. Introduce the angular integral and a positive normalization

$$
\mathcal J^a=\int_B G w^a\,dV_\gamma,\qquad
C=\frac{1}{32\pi G_5}\int_B |Y|_\gamma^2\,dV_\gamma>0,\qquad a=v,r .
$$

**Identity.** For arbitrary smooth local solutions, one has

$$
\mathcal J^a=C\big(f_1 D^a f_2-f_2 D^a f_1\big).
\tag{1}
$$

This uses the full gravitational symplectic current on the reconstructed fields. No normalization of a Hertz-potential angular operator enters.

First compute the $v$ component in genuine Gaussian null coordinates $\rho=Gr$. In these coordinates the volume element has no $G$ factor. Since $p_{\rho\mu}=0$ we have $p^{v\mu}=0$. In the first term, $\nabla_d p_{\rho f}=-\Gamma^\nu_{d\rho}p_{\nu f}$ and only $d=v$ could contribute because $\Gamma^i_{\rho j}=\Gamma^i_{\rho\rho}=0$, so this term vanishes. The second term uses only the angular blocks $p_{ij}=fY_{ij}$ and $\nabla_\rho p_{ij}=G^{-1}f_r Y_{ij}$. Returning to $r$ gives (1) for $a=v$ pointwise before angular integration, with the respective angular density in place of $C$.

Both sides are conserved. For the left side use the linearized Einstein equations and integrate the angular divergence over the compact section. For the right side use the radial Klein–Gordon equation. Therefore their difference in the $r$ component is independent of $r$ at fixed $v$. To see that there is no integration function, the following argument only uses local fields.

Put $u=T+1/r,\ v=T-1/r$. The wave equation is
$f_{uv}=-\lambda f/(u-v)^2$. For either wave set $\zeta_0=f$ and

$$
\zeta_j=\left(\partial_v-\frac{2(j-1)}{u-v}\right)\zeta_{j-1}.
$$

In this formula $\partial_v$ holds $u$ fixed. Induction gives

$$
\partial_u\zeta_j=\frac{j(j-1)-\lambda}{(u-v)^2}\,\zeta_{j-1}.
\tag{2}
$$

On shell, the difference under consideration is a bilinear local expression in finitely many pure $u$ derivatives and $\zeta_j$ of the two waves, with coefficients depending on $u,v$. These jets are freely prescribable by giving smooth data on intersecting null curves, with the shared value at the intersection. Its $u$ derivative is identically zero. The highest pure $u$ derivative forces independence of the preceding one, all the way down to $\zeta_0$. Comparing the coefficients of the free $\zeta_0$ now gives independence of $\zeta_1$, followed successively by all $\zeta_j$ using (2). The factors never vanish in the range considered. The expression is independent of both waves and bilinear, hence zero. This proves the second component of (1).

## Canonical energy

On a static slice $T=\text{constant}$, $\partial_T=\partial_v$ in the ingoing chart, and the reconstruction commutes with this Killing field. The canonical energy with compactly supported data is $W_\Sigma(p,\mathcal L_{\partial_T}p)$, with no corner contributions. Equation (1) therefore gives

$$
\frac{\mathcal E}{C}=\int_0^\infty (f_T^2-f f_{TT})\frac{dr}{r^2}
=\int_0^\infty\left(\frac{f_T^2}{r^2}+r^2 f_r^2+\lambda f^2\right)dr .
\tag{3}
$$

Here $f_r$ holds $T$ fixed. The second equality uses integration by parts for compact data. With $z=1/r$, the first expression is $\int(f_T^2-f f_{TT})\,dz$. It continues to make sense on the smooth operator domain in the [reflecting problem](reflecting.md). For a nonzero oscillatory coefficient at $z=0$ the integration by parts in the second expression generally has a nonconvergent endpoint term. We use the symplectic expression in that case.

## A common compact wave packet

Set $y=\log z$. Define $\rho_0(s)=c\exp[-1/(1-s^2)]$ for $|s|<1$, zero elsewhere, with $c$ chosen for integral one. Let $b(y)=\cos(\pi y/160)$ on $[-80,80]$ and zero elsewhere. Use ordinary convolution on the line to form

$$
w=\rho_0*b,\qquad f(0,z)=\sqrt z\,w(\log z),\qquad f_T(0,z)=0.
$$

The packet is smooth and supported on $e^{-81}\le z\le e^{81}$. Its width is large because the spectral gaps below the bound are small. This is a finite interval strictly inside the Poincaré slice. The function $w$ is even, so the numerical implementation can evaluate it with $\log r$ instead.

All radial and time derivatives for the metric Cauchy data have this same support by the wave equation. The induced metric and second fundamental form perturbations satisfy the linearized constraints because the reconstruction solves every spacetime equation. The data vanish near the two ends, so the first variations of surface charges there vanish, and regular polar charts at the axes require no extra boundary data. Even with $f_T=0$ the metric generally has nonzero Killing derivative. The packet is physical by the curvature test in [§5 of the reconstruction](hertz.md#5-nontriviality-and-the-role-of-the-hertz-potential).

Writing $\beta^2=-\lambda-1/4$, (3) becomes

$$
\mathcal E/C=\|w'\|_2^2-\beta^2\|w\|_2^2 .
$$

Young's inequality gives $\|w'\|_2\le \|b'\|_2=(\pi/160)\sqrt{80}$. The translation estimate $\|b(\cdot-s)-b\|_2\le |s|\|b'\|_2$ gives $\|w\|_2\ge(1-\pi/160)\sqrt{80}$. Therefore

$$
\frac{\|w'\|_2^2}{\|w\|_2^2}\le
\left(\frac{\pi}{160-\pi}\right)^2<0.000402 .
$$

The two [interval proofs](../spectrum/verify.py) give $\beta^2>0.00045$ and $\beta^2>0.00078$ respectively. Both energies are strictly negative. The inequality survives a change in $w$ of at most $10^{-9}$ in sup norm and in its first derivative, supported on the same interval. Indeed each $L^2$ error is then at most $\sqrt{162}\,10^{-9}$. This margin will allow a choice of [globally evolving data](reflecting.md).

Logarithmic translations with disjoint supports produce arbitrarily large finite-dimensional subspaces of compact data with negative-definite energy. For any smaller strict BF gap, replacing 160 by $L>\pi(1+1/\beta)$ yields the same construction with support in $|\log z|\le L/2+1$. No fixed reflecting evolution for generic translated data is inferred.

## Numerical checks

[The direct check](current_check.py) evaluates the coordinate Einstein current with the first derivatives of $p$ and $\mathcal L_{\partial_T}p$, and integrates over the section using 64 Gauss nodes. It compares both components in (1) at $r=0.75,1,1.5$, including the change of variables between ingoing and static coordinates. On this central portion the mollification multiplies the pure cosine by a constant common to both sides. The code omits this factor in the current comparison and restores it in the independent metric and curvature comparison. A complex harmonic uses the Hermitian pairing, equivalent to summing the real and imaginary pairings. The numerical normalized energies $\mathcal E/(C\|w\|_2^2)$ are approximately $-8.38539\cdot10^{-5}$ and $-4.05757\cdot10^{-4}$ for the unmodified packets. The proof of negativity uses only the rigorous inequalities above.
