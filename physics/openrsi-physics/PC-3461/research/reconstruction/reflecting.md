# Compact perturbations with growth at a fixed reflecting phase

**Statement.** Fix one of the two certified negative BF margins. Fix *any* real, time-independent reflecting phase of the separated neutral radial variable. There are special real smooth compactly supported gravitational Cauchy data on the Poincaré throat with all the following properties.

* They satisfy the linearized Einstein constraints and have strictly negative gravitational canonical energy.
* They have a solution for every finite Poincaré time, with zero integrated symplectic flux in this sector at the timelike end. The solution extends smoothly through finite points on the future horizon and likewise on the past horizon.
* A gauge-invariant radiative curvature component grows exponentially on a fixed interior region as $T\to+\infty$.

The reflecting phase is an **additional choice** on the separated mode. It is not derived from a five-dimensional exterior. The result is an existence statement, **not well-posed evolution for general data**. In fact the unmodified positive packet of [the energy calculation](energy.md) does not evolve globally under the same prescription, as [the projection obstruction](radial.md#3-reflecting-phase-and-its-obstruction) shows. A finite truncation of the construction below cannot substitute for its exact cancellations.

## 1. The spectrum at the timelike end

Set $z=1/r$, $\lambda=-1/4-\beta^2$ with $\beta>0$, and consider

$$
H=-\frac{d^2}{dz^2}+\frac{\lambda}{z^2},\qquad f_{TT}+Hf=0
$$

on $L^2(0,\infty;dz)$. Use the self-adjoint realization with the leading coefficient pair in
$\sqrt z\,[A\cos(\beta\log z)+B\sin(\beta\log z)]$ restricted to a fixed real line at $z=0$. There is no condition at the limit-point end $z=\infty$.

By [Dereziński and Richard, Theorem 5.5(ii) and §6.1](https://arxiv.org/pdf/1604.03340#page=29), the negative spectrum consists of the simple eigenvalues

$$
-\kappa_n^2,\qquad \kappa_n=\kappa_0\exp(\pi n/\beta),\quad n\in\mathbb Z .
$$

The phase fixes $\kappa_0>0$ up to relabeling. Indeed at $-\kappa^2$ the square-integrable solution at infinity is proportional to $\sqrt z\,K_{i\beta}(\kappa z)$. Varying $\log\kappa$ rotates its asymptotic coefficient pair at rate $\beta$. The line condition fixes that angle modulo $\pi$. Between these eigenvalues the Green kernel from the two endpoint solutions defines a bounded resolvent. This follows directly from their $O(\sqrt z)$ behavior at zero and exponential bounds at infinity for fixed $\kappa>0$.

## 2. Remove the fast modes while keeping compact support

Let $f_0=\sqrt z\,w(\log z)$ be the cosine packet convolved with the unit mollifier in [the energy estimate](energy.md). Set $q=\exp(-2\pi/\beta)$. Choose an integer $N$ large enough as specified below. The entire function

$$
P_N(s)=\prod_{n=N}^\infty(1+s/\kappa_n^2)
=\sum_{j=0}^\infty c_j s^j,\qquad
c_j=\frac{\kappa_N^{-2j}q^{j(j-1)/2}}{\prod_{i=1}^j(1-q^i)}
$$

has $P_N(-\kappa_n^2)=0$ for $n\ge N$. The coefficients follow by comparing powers in $P_N(s)=(1+s/\kappa_N^2)P_N(qs)$. We define **new initial data** by the differential series

$$
f_N=\sum_{j=0}^\infty c_j H^j f_0,\qquad f_T(0,z)=0 .
\tag{1}
$$

Every summand is supported on $[e^{-81},e^{81}]$. We prove convergence with all derivatives on that same interval. This use of a local differential series is important. Orthogonal projection away from the unwanted bound states would generally lose compact support.

Write $y=\log z$ and $D=d/dy$. Direct conjugation gives

$$
H^j f_0=\sqrt z\,e^{-2jy}R_j(D)w,\qquad
R_j(D)=\prod_{m=0}^{j-1}\big[-(D-2m)^2-\beta^2\big].
\tag{2}
$$

The mollifier satisfies $\|\rho_0^{(k)}\|_\infty\le4\cdot18^k(k!)^2$. To see this, its normalization constant is at most $e^{4/3}<4$ by integrating on $[-1/2,1/2]$. At an interior real point $s$ put $\delta=1-|s|$. On the complex disk of radius $\delta/2$ around $s$,

$$
\Re\frac{1}{1-\zeta^2}=\tfrac12\Re\left(\frac{1}{1-\zeta}+\frac{1}{1+\zeta}\right)
\ge\frac{1}{9\delta}.
$$

Use the nearer pole for the lower bound and positivity for the other term. Cauchy's estimate and $t^k e^{-t}\le k!$ give the claimed inequality and flatness at the endpoints. Convolution then yields $\|D^k w\|_\infty\le8\cdot18^k(k!)^2$.

For fixed derivative order $a$, the sup norm of $D^a(e^{-2jy}R_j w)$ is bounded by

$$
e^{162j}(1+2j)^a\big[(1+2j)^2+\beta^2\big]^j\,8\cdot18^{2j+a}((2j+a)!)^2 .
\tag{3}
$$

This follows by summing the absolute polynomial coefficients. Its logarithm is $O_a(j\log(j+1))$. The factor $q^{j(j-1)/2}$ gives quadratic decay in the logarithm, proving the asserted convergence and support. In particular $f_N\in C_c^\infty(0,\infty)$ lies in every power domain of $H$.

**A sufficient choice of cutoff.** Put
$$
C_\beta=24\cdot18^3\cdot3^6(9+\beta^2),\qquad
\kappa_N^2\ \ge\
\frac{10^{10} e^{162} C_\beta(1+9\beta/\pi)^9}{1-q}.
\tag{4}
$$
For $j\ge1$ and $a=0,1$, (3) is at most $[e^{162} C_\beta j^9]^j$ by $2j+1\le3j$ and $(2j+1)!\le(3j)^{3j}$. Also $j^9e^{-\pi(j-1)/\beta}\le(1+9\beta/\pi)^9$ by maximization on $[1,\infty)$. Thus (4) bounds each weighted term in (1) after division by $\sqrt z$, and each first log derivative, by $10^{-10j}$. Consequently $w_N=f_N/\sqrt z$ in the $y$ coordinate differs from $w$ by less than $10^{-9}$ in both sup norms. The strict negative energy in (3) of [the energy proof](energy.md) persists. We use the exact angular eigenvalue in this prescription. The numerical examples illustrate the scales only.

## 3. All finite times and observable growth

For an eigenfunction $\phi_n$ at $-\kappa_n^2$, integration by parts in each compact summand and convergence in $L^2$ give

$$
\langle\phi_n,f_N\rangle=P_N(-\kappa_n^2)\langle\phi_n,f_0\rangle .
$$

All coefficients with $n\ge N$ vanish **exactly**. On their orthogonal complement $H$ is bounded below by $-\kappa_{N-1}^2$. On this reducing subspace let $f(T)=\cos(T\sqrt H)f_N$, interpreting the multiplier on negative spectrum as $\cosh(T\sqrt{-s})$. Each fixed finite time and every time derivative is defined in every power domain because the negative part is now bounded and the positive part costs at most polynomial factors for derivatives. Interior elliptic regularity makes this a smooth solution of the original local PDE. Uniqueness on this restricted class follows from the spectral theorem.

Since $\langle f_N,Hf_N\rangle<0$, there is a nonzero negative spectral component. There is a largest occupied index $n_*<N$, with $\kappa_*=\kappa_{n_*}>0$. After multiplication by $e^{-\kappa_*T}$, $f(T)$ converges to a nonzero multiple of $\phi_{n_*}$ in every graph norm as $T\to+\infty$. The same holds for time derivatives with the corresponding powers of $\kappa_*$. Indeed every other negative component grows at most at rate $\kappa_{n_*-1}$, and the nonnegative component is bounded in each required norm. On interior compact intervals this gives convergence with all derivatives by local regularity.

The reconstructed metric has gauge-invariant radiative block $-U f_{rr}/(2G)$ in the $\rho=Gr$ frame, with the radial derivatives of $f$ taken at fixed $v$. Apply this operator to the growing term $e^{\kappa_*T}\phi_{n_*}$. Its radial second derivative cannot vanish identically, by the [affine obstruction](hertz.md#5-nontriviality-and-the-role-of-the-hertz-potential). On some fixed compact interior region the radiative block therefore grows at rate $\kappa_*$. This excludes pure gauge growth.

## 4. Admissibility and limits

At $z=0$ the domain condition and variation of constants give the fixed leading phase for each time derivative. More explicitly, for $Hh=g\in L^2$ the two zero-energy solutions are $\sqrt z\,z^{\pm i\beta}$. Integrating the variation-of-constants terms from zero gives $o(z^{3/2})$ errors in $h$ and $z h_z$ beyond their leading oscillatory terms, since $\int_0^z \sqrt s\,|g(s)|ds=o(z)$. These estimates also hold for time derivatives. The equation yields further bounds for log derivatives. In the static orthonormal frame the lifted components are $O(\sqrt z)$ since $F/r=z(f_T-f_z)/\lambda$ and $J/r^2$ uses the same bounded log derivatives. Their first frame derivatives are $O(\sqrt z)$ as well. Thus the symplectic density integrated in $dz$ is locally integrable at the end. The end Wronskian vanishes for any two solutions in the same real sector and phase, so the **angularly integrated gravitational symplectic flux** vanishes by the [current identity](energy.md). In particular energy is finite and conserved. The bare gradient-plus-potential integral without the boundary term need not converge at later times.

For each finite $T$ the solution vanishes at sufficiently large $z$ by ordinary local finite propagation from the initial support. In any backward cone avoiding $z=0$ the local equation uniquely determines the solution, even though the spectral construction selected a restricted data space. At the future horizon put $u=T+z$, $v=T-z$, $\eta=1/u$. The regular equation $f_{\eta v}=\lambda f/(1-\eta v)^2$ and zero data along $v=v_0<-e^{81}$ give smooth extension across $\eta=0$ on every finite $v$ interval by the [characteristic argument](radial.md#horizon-extension-for-compact-data-that-do-evolve). Time symmetry and the outgoing formulas in [the reconstruction](hertz.md) give the past extension. No uniform smallness at infinite time is claimed.

The end condition acts on **one separated radial sector**. It is a zero-flux prescription for these perturbations. It does not specify a complete gravitational boundary value problem for every field, and it does not imply smooth conformal compactification. The unbounded negative spectrum makes the unrestricted solution multiplier unbounded at any nonzero time on $L^2$ and in every finite graph norm of $|H|$, as is seen on individual bound states. This proof shows how special compact data evade the obstruction. It gives no evolution theorem for generic data and no claim of instability of an asymptotically AdS black-hole exterior.

## 5. Choice of growth rate and checks

One can ensure that the largest retained index $N-1$ actually occurs by taking $N$ even larger if necessary, so that $\kappa_{N-1} e^{-81}>\sqrt{-\lambda}$. For this state the ODE is $\phi''=(\kappa_{N-1}^2+\lambda/z^2)\phi$, with a strictly positive coefficient on $[e^{-81},\infty)$. The decaying eigenfunction has no zero there. Otherwise integration from that zero to infinity against $\phi$ would give a negative integral of the squared derivative equal to a positive integral. Its inner product with the nonnegative initial packet is therefore nonzero. The product $P_N(-\kappa_{N-1}^2)=\prod_{j\ge1}(1-q^j)$ is strictly positive. Thus this choice gives rate $\kappa_{N-1}$ for the modified data. Neither the size of the initial projection nor the onset time of visible growth is uniform in $N$.

[The accompanying checks](reflecting.py) verify the conjugation and product recurrences and the energy margin with Arb. They illustrate the scale of the correction using numerical eigenvalues for the phase labeled by $\kappa_0=1$. In both numerical examples the first index satisfying (4) is 1. This index is illustrative. Existence and growth use the exact eigenvalue, with an arbitrarily large cutoff satisfying the inequalities. The code evaluates a few terms of the correction, without simulating the exact reflected solution.
