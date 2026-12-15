# Superradiant gravitational modes on the equal-spin Kerr control

Consider the extremal five-dimensional equal-spin Kerr–AdS exterior with the spherical cover, positive spin, AdS radius one and round fixed boundary. Use $e^{-i\omega v}$ with $v$ the advanced coordinate in the nonrotating boundary frame. Here $s=r_+^2>0$, $\Omega_H=\sqrt{1+1/(2s)}$ and $(m_\psi,m_\phi)=(2K,0)$ with integer $K\ge2$.

**Claim in this separated Kerr sector.** Write $A=1+3s$. Whenever
$$
 \nu^2=\frac{K}{A}+\frac{K^2}{2A^2}-\frac14>0,
$$
there is a sequence of smooth ingoing, reflecting, physical helicity-two perturbations with
$$
 0<\operatorname{Re}\omega_n<2K\Omega_H,\quad
 \operatorname{Im}\omega_n>0,\qquad
 \frac{\omega_{n+1}-2K\Omega_H}{\omega_n-2K\Omega_H}
 \longrightarrow e^{-\pi/\nu}.
$$
Here $\nu$ denotes the positive root. The argument below proves existence for sufficiently large indices by matching two *linear* equations with controlled errors. It supplies no effective first index. A separate numerical calculation locates individual roots. The argument uses the equal-spin symmetry and the exact Kerr radial potential. It does not prove instability or an infinite sequence for any non-Kerr geometry.

## A physical tensor and its radial equation

Use the [background and radial notation](README.md#reduction-at-fixed-dilaton) there, with $\eta=d\psi+\cos\theta\,d\phi/2$ and $C=-\sqrt e/(x^2+d)$. Perturb by the complex tensor
$$
 h=\frac{x}{4}S(x)e^{-i\omega v+2iK\psi}
       (\sin\theta)^{K-2}(d\theta-i\sin\theta\,d\phi)^2 .
$$
Use the real or imaginary part for real data. In complex coordinates on the unit sphere
$z_1=e^{i(\psi+\phi/2)}\cos(\theta/2)$ and
$z_2=e^{i(\psi-\phi/2)}\sin(\theta/2)$, the angular factor is
$(2z_1z_2)^{K-2}[2(z_1\,dz_2-z_2\,dz_1)]^2$.
This also proves regularity at both rods. The bracket is $SU(2)$ invariant and the monomial belongs to spin $j=K-2$.

On each three-sphere the tensor is horizontal, trace-free and divergence-free. [An exact calculation](charged_check.py) checks these properties directly. The restriction to this orbit of a pure gauge perturbation is a tangential symmetrized derivative plus a linear combination of the two second fundamental forms with point-dependent coefficients. Each second fundamental form is isotropic on the horizontal two-plane by symmetry. Both terms are orthogonal to this angular tensor on the compact orbit, the derivative term by integration by parts. A nonzero solution therefore has physical content.

Put $\varphi=x\sqrt b$, $Z=\omega+2K C$, $W=2K^2 x/b-2K$. The linearized Einstein equations reduce to
$$
 (2B S')'-W S-i[(\varphi Z)'S+2\varphi Z S']=0. \tag{1}
$$
For reproducibility [charged_check.py](charged_check.py) checks all 15 components of $\delta(\mathrm{Ric}+4g)$ symbolically using [the coordinate curvature formula](reconstruction.py). It allows arbitrary radial two-jets of $H,f,C,b,S$ in the ansatz of the homogeneous calculation. After subtracting the background horizontal Einstein residual times the fractional perturbation, the coefficient of the angular tensor including $x/4$ is $-1/2$ times
$$
 \frac{(H f\varphi S')'}{H\varphi}
 -\frac{i}{H}\left[2ZS'+(Z'+Z\varphi'/\varphi)S\right]
 -(4K^2/b-4K/x)S .
$$
Kerr has $H f\varphi=2B$ and $H\varphi=x/2$, giving (1). In particular this is a metric perturbation with a fixed boundary metric when $S=O(x^{-2})$.

Let $\omega_H=2K\Omega_H$, $k=\omega-\omega_H$, $y=x-s$, $a=A+y$. Multiplication by the radial phase
$\Phi=S\exp[-i\int^x Z\varphi/(2B)\,dx]$
gives the static equation $(2B\Phi')'+[(\varphi Z)^2/(2B)-W]\Phi=0$. Since $B=y^2a$ and $Z=k+\omega_H[1-(s^2+d)/(x^2+d)]$, its exact form is
$$
 y^2\Phi''+(2+P)y\Phi'+\left[V+\frac{k}{y}H_1+
                 \frac{k^2}{y^2}G\right]\Phi=0,\tag{2}
$$
$$
 P=\frac y a,\quad V=\frac K a+\frac{K^2 x}{2s a^2},\quad
 H_1=\frac{\omega_H x(x+s)}{2a^2},\quad G=\frac{x(x^2+d)}{4a^2}.
$$
This rational simplification is also tested symbolically. At $y=0$ write
$$
 \alpha=\sqrt{G(0)}=\frac{\varphi_H}{2A},\qquad
 \beta=\frac{K}{A}\sqrt{\frac{1+2s}{1+s}} .
$$
Then $H_1(0)=2\alpha\beta$ and $V(0)=1/4+\nu^2$.

## Outer and inner limiting solutions

For $k=0$ take $z=y/(A+y)$, $p=-1/2+i\nu$, $\ell=K\Omega_H/A$. Equation (2) becomes
$$
 z^2(1-z)\Phi_{zz}+z(2-z)\Phi_z+
 [1/4+\nu^2+\ell^2 z]\Phi=0 .
$$
At infinity the reflecting solution is
$$
 \Phi_o=z^p(1-z)^2\,
 {}_2F_1(2+p-\ell,2+p+\ell;3;1-z).
$$
Near $z=0$ the coefficients of $z^p,z^{\bar p}$ are respectively
$$
 c=\frac{2\Gamma(-2i\nu)}
   {\Gamma(1-p+\ell)\Gamma(1-p-\ell)},\qquad \bar c .
$$
This uses the [Gauss connection formula](https://dlmf.nist.gov/15.8.E4). For nonzero small $k$ retain the normalization $\Phi_o/(1-z)^2\to1$ at infinity. In $1/y$ the boundary is regular singular with indicial powers 2 and 0. The larger-power Frobenius solution and its continuation to any fixed $y>0$ are holomorphic in $k$ because the recurrence divisors for the succeeding powers are $j(j+2)$ for $j\ge1$.

Set $k=\epsilon\lambda$ with $\epsilon>0$, keeping $\lambda$ in a closed disk in the upper half-plane. Write $r=\epsilon/y$. At fixed $r$ the limiting inner equation as $\epsilon\to0$ is
$$
 \Phi_{rr}+\left[\alpha^2\lambda^2+
 \frac{2\alpha\beta\lambda}{r}+\frac{1/4+\nu^2}{r^2}\right]\Phi=0 .
$$
With $w=-2i\alpha\lambda r$ the decaying solution is $W_{i\beta,i\nu}(w)$, up to a nonzero factor, by the [Whittaker large-argument asymptotic](https://dlmf.nist.gov/13.14.E21). At small $w$ its coefficients of $w^{1/2+i\nu},w^{1/2-i\nu}$ are
$$
 b_-=\frac{\Gamma(-2i\nu)}{\Gamma(1/2-i\nu-i\beta)},\qquad
 b_+=\frac{\Gamma(2i\nu)}{\Gamma(1/2+i\nu-i\beta)}
$$
by the [Whittaker connection formula](https://dlmf.nist.gov/13.14.E33). Use the principal logarithm of $-i\lambda$ throughout.

## Error control at the irregular end and in the overlap

Here are details to justify using those two limiting solutions to count zeros. All estimates in this section are uniform on the disk. For fixed $\epsilon$ the exact inner equation in $r$ is
$$
 \Phi_{rr}-\frac{P}{r}\Phi_r+
   \left[\lambda^2G+\frac{\lambda H_1}{r}+\frac{V}{r^2}\right]\Phi=0 ,
 \qquad y=\epsilon/r.
$$
Factor $\Phi=e^{i\alpha\lambda r} r^\rho h$, where
$\rho=i[\beta+\epsilon\lambda G'(0)/(2\alpha)]$.
This cancels both the constant and $1/r$ terms in the coefficient of $h$. The remaining equation is $h''+D h'+E h=0$ with $D=2i\alpha\lambda+2\rho/r-P/r$ and $E=O(r^{-2})$. In particular $\operatorname{Re}D<-c_0<0$ for $r\ge R$ large enough. The solution with $h\to1$ is constructed by
$$
 h'(r)=\int_r^\infty e^{\int_r^u D(t)\,dt} E(u)h(u)\,du,\qquad
 h(r)=1-\int_r^\infty h'(u)\,du .
$$
The composed linear integral operator on bounded $h$ has norm at most $\mathrm{const}/R$. Choosing $R$ once makes it a contraction. All coefficients are holomorphic for $\lambda$ in a neighborhood of the disk and $\epsilon$ near zero, also complex for this fixed-$r$ construction. Uniform Neumann convergence and continuation along $1\le r\le R$ show the data at $r=1$ differ by $O(\epsilon)$ from the limiting data, holomorphically in $\lambda$. The limiting normalization is $(-2i\alpha\lambda)^{-i\beta} W_{i\beta,i\nu}(w)$.

The factor removed here agrees with the static radial phase up to a nonzero constant and a factor analytic at $y=0$. Indeed the derivative of the phase integral is $\alpha k/y^2+[\beta+k G'(0)/(2\alpha)]/y+O(1)$. The residual function $h$ has a smooth expansion in $1/r$ to all orders. To see this, recursively substitute a polynomial in $1/r$ of degree $N$ starting with 1. At order $r^{-j-1}$ the new divisor is $-2i\alpha\lambda j$. For residual $O(r^{-N-2})$ the same integral bound on each tail gives error $O(r^{-N-1})$ and derivative error $O(r^{-N-2})$. Further derivatives follow by differentiating the equation, taking $N$ arbitrarily large for each prescribed derivative order. Thus $S$ is smooth up to the future horizon. A second independent static solution grows exponentially by reduction of order when $\operatorname{Im}\lambda>0$.

For the overlap put $t=\log y$ and $U=\sqrt y\,\Phi$. Equation (2) reads
$$
 \ddot U+P\dot U+
 [V-1/4-P/2+(k/y)H_1+(k/y)^2G]U=0.
$$
The limiting outer first-order system for $(U,\dot U)$ on $0<y\le1$ is the constant oscillator of frequency $\nu>0$ plus an $O(y)$ matrix, integrable in $dt$. Hence the transfer matrices are uniformly bounded in either direction, by variation of constants against the bounded oscillator group and Grönwall's inequality. On $\sqrt\epsilon\le y\le1$ the difference from this system has integral norm $O(\sqrt\epsilon)$, by integrating $\epsilon/y+\epsilon^2/y^2$. The exact outer data at $y=1$ differ by $O(\epsilon)$. Therefore the data at $y=\sqrt\epsilon$ differ by $O(\sqrt\epsilon)$.

For the inner comparison use $\tilde t=\log(y/\epsilon)$ and $\tilde U=\sqrt{y/\epsilon}\,\Phi$. The limiting oscillator now has an integrable perturbation $O(e^{-\tilde t})$ for $\tilde t\ge0$. Up to $y=\sqrt\epsilon$ the coefficient differences are $O(y)$, with integral $O(\sqrt\epsilon)$. The same transfer estimate starting at $r=1$ proves an $O(\sqrt\epsilon)$ error for the normalized inner data. Finally the leading two powers in each connection formula have errors of this same order for the corresponding normalized data and their logarithmic derivatives. This follows from the convergent local Frobenius series with $z,w=O(\sqrt\epsilon)$.

## Matching and existence

Use the basis with columns $(1,\pm i\nu)^T y^{\pm i\nu}$ at the match. The basis and inverse are uniformly bounded. To leading order the ratio of the minus to plus coefficient for the outer data is $(\bar c/c) A^{2i\nu}$. For the inner data it is $(b_-/b_+)(-2i\alpha k)^{2i\nu}$. The leading plus coefficients are bounded away from zero by the gamma formulas and compactness of the disk. Thus the vanishing Wronskian is equivalent to the vanishing of a holomorphic function of $\lambda$ of the form
$$
 \left(\frac{-2i\alpha\epsilon\lambda}{A}\right)^{2i\nu}
 -D_*+O(\sqrt\epsilon),\qquad D_*=\frac{\bar c}{c}\frac{b_+}{b_-}.
$$
By the [gamma modulus identity](https://dlmf.nist.gov/5.4.E4),
$$
 |D_*|^2=\frac{\cosh[\pi(\beta-\nu)]}{\cosh[\pi(\beta+\nu)]},
 \qquad
 0<\vartheta=-\frac{\log|D_*|}{2\nu}<\frac{\pi}{2}.
$$
The strict upper bound follows from $|(\log\cosh x)'|<1$. Set
$$
 q=e^{-\pi/\nu},\qquad
 \lambda_*=\frac{iA}{2\alpha}
 \exp\!\left[\frac{\arg D_*}{2\nu}+i\vartheta\right].
$$
This lies strictly in quadrant II. Take $\epsilon=q^n$ and choose the disk around $\lambda_*$ small enough that it stays in that quadrant and its $q^n$ dilates are disjoint. The leading function is independent of $n$ and has a simple root at $\lambda_*$. Shrink the disk to exclude other zeros. By Rouché's theorem the exact matching function has one simple zero there for every sufficiently large $n$. The uniform error and simplicity give
$$
 k_n=q^n(\lambda_*+O(q^{n/2})) .
$$
This proves the claim within the separated radial problem. Simplicity here concerns the scalar Wronskian at fixed angular labels. No inference about multiplicity in the unrestricted Einstein problem is required.

## Numerical cross-checks

At $s=7/5$, $K=4$ the threshold is $9.31971796017$. The growing mode $\omega\simeq9.08718649243+0.01826878273i$ was found with both [ingoing collocation](charged_kerr.py) and [static shooting](charged_shoot.py). [Selected frequencies](charged_modes.csv) cover $K=3,\dots,8$ on this seed and $K=2$ at $s=3/5$. The two formulations agreed within $5\times10^{-10}$ on these samples. These are empirical discrepancies, with no interval error bounds. The scan selects the lowest real part among positive-growth candidates in the superradiant range at one resolution and tests it under changes of grid, contour and formulation. Single-grid candidates near threshold can be spurious.

For collocation use the same factor $S=u^4T$ as in the [neutral control](README.md), replace its $W$ by the charged $W$, and replace $\omega$ by $Z$ including the derivative term of (1). For static shooting the code integrates the logarithmic equation, both from large $y$ with $\dot U/U=-3/2$ and from large $r$ with $\dot U/U=1/2-i\alpha\lambda r-\rho$. It matches the two vectors by their normalized determinant. Slightly rotating the inner radius towards the upper half-plane increases the attenuation of the unwanted branch in outward integration when $\operatorname{Re}k<0$.

The [eight near-threshold checks](charged_tower.csv) use real radial shooting and a separate rotated path, never subtracting nearly equal order-one frequencies to form the detuning. At $K=4$, $s=7/5$, the predicted ratio is $q\simeq0.03081526749$. The relative discrepancy of the leading formula for $k_n$ is about $0.38$ at the first displayed root, $0.0015$ at the third and $1.0\times10^{-10}$ at the eighth. The two shooting paths agreed within $1.4\times10^{-12}$ *relative to the detuning*. This checks the asymptotic normalization and phase. It does not identify which finite roots fall within any rigorous error tolerance.

Run in this directory with SciPy, NumPy and SymPy installed.

~~~sh
python3 -B charged_check.py
python3 -B charged_verify.py
~~~
