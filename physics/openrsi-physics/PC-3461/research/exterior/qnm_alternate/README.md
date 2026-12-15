# Physical checks for odd and rotating gravitational modes

## A slow odd mode

We matched one damped axisymmetric candidate from the $j=1$ sector of equal-spin extremal Kerr–AdS to the two $\tau=\pm0.1$ numerical exteriors. The $j$ used here is the Legendre degree of the harmonic on the base two-sphere. The deformed geometries couple the odd degrees. In this first test $m_\psi=m_\phi=0$. Time dependence is $e^{-i\omega_v v}$, with reported frequencies $\omega=\omega_v/C$ in the [mean lapse convention](../qnm_ingoing/README.md). Each eigenproblem holds its own conformal boundary metric fixed. The three backgrounds have different boundary sources.

| $\tau$ | $j_{\max}$ | $\omega$ | peak Einstein residual | Ward residual |
|---:|---:|---:|---:|---:|
| 0 | 1 | $2.01539859-0.10641250i$ | $1.4\,10^{-8}$ | $4.1\,10^{-10}$ |
| $+0.1$ | 15 | $2.01491572-0.10636499i$ | $2.0\,10^{-7}$ | $5.2\,10^{-7}$ |
| $-0.1$ | 15 | $2.01493209-0.10641301i$ | $2.1\,10^{-7}$ | $7.9\,10^{-7}$ |

These rows use order 20 from [odd_multi.csv](odd_multi.csv) and [crosschecks.csv](crosschecks.csv). The deformed results move by less than $10^{-9}$ in complex frequency under a combined change to $j_{\max}=11$, order 16, background degree 20, contour slope $0.75$, radial scale $3.6$ and trace penalty $0.3$. With finer angular sampling near the axes the peak horizon residual reaches $3.4\,10^{-7}$ and the Ward residual $1.6\,10^{-6}$. The horizon residual stops improving at the last resolution. Frequency agreement alone does not give an error bound.

[odd_multi.py](odd_multi.py) uses the [five-panel Lorenz-gauge tensor pencil](../qnm/) with a shifted inverse near $2.015-0.106i$. [odd.py](odd.py) tests a different radial discretization with a continuously curved inner contour and a single real outer panel. They share the projected wave equations. The real Kerr calculation in [odd.csv](odd.csv) is a consistency check. At an extremal horizon an outgoing exponential can be smooth and flat on the real axis for damped frequencies. On the complex ray $z\propto 1-i\kappa$ all contour calculations below satisfy $\operatorname{Im}\omega+\kappa\operatorname{Re}\omega>0$, so that the leading outgoing exponential would grow toward the horizon. This retarded continuation prescription still needs control of the full irregular system to become a proof. It does not address the zero-frequency cut.

## Checks outside the reduced pencil

[filter_mode.py](filter_mode.py) evaluates $\delta(\operatorname{Ric}_{ab}+4g_{ab})$ directly by differentiating the coordinate Christoffel symbols. It also evaluates $\nabla^a h_{ab}-\nabla_b\operatorname{tr}(h)/2$ and the trace. The peak norms on the sampled mesh are divided by the peak perturbation norm (columns **ein**, **lorenz**, **trace**). Norms use a positive cometric $J^{ab}=g^{ab}+2u^au^b$ where $u$ is dual to the normalized timelike form $dv-\alpha dz$ with $\alpha=g^{vz}/(1+\max(g^{zz},0))$. For the complex panel the norm uses the metric at $\operatorname{Re}z$. The equations themselves use the complex point. **horizon** and **outer** restrict the Einstein check and its normalization to the horizon and the real exterior panels. The two-panel table uses the real outer panel for the unprefixed Einstein and gauge checks and reports separate inner residuals including $z=0$.

For a direct gauge check, let $M$ be the angular $2\times 2$ Gram matrix for $\partial_\psi,\partial_\phi$. An axisymmetric diffeomorphism changes it by
$$
(\mathcal L_X g)_{AB}=X^z\partial_z M_{AB}+X^\mu\partial_\mu M_{AB}.
$$
Project $h_{AB}$ orthogonally to both of these matrices with the inner product $\operatorname{tr}(M^{-1}A^\dagger M^{-1}B)$. The peak projected norm divided by the peak full perturbation norm on the real outer mesh is **orbit**. A positive numerator excludes pure gauge at the continuum level. A zero numerator is inconclusive. The ratio depends on the full perturbation normalization. This also tests a general smooth pure gauge that produces an axisymmetric perturbation, since one can average the generator over the compact rotational torus.

The optional **physical** diagnostic in `report()` removes $\mathcal L_X g$ from the entire tensor. Solve for $X$ from the three $h_{vI}$ for $I=v,\psi,\phi$ and two independent $h_{AB}$, then differentiate this system for $\partial X$. This requires $\omega_v\ne 0$ and an invertible local system. **usable** is the fraction of points with row-scaled condition number below $10^8$. Derivatives and inversion can amplify errors, so **orbit** is the simpler diagnostic in the tables.

## Rotating modes and the gauge obstruction

For the separate [growing-mode search](../qnm/growth.py) let $m=m_\psi=2K\ne0$, $m_\phi=0$ and $\omega_v=C\omega-mQ$. The angular Gram test alone would be invalid. Restrict instead to two directions tangent to the complexified Killing orbits, with components in the order $v,\psi,\phi$,
$$
L_1=(m,\omega_v,0),\qquad L_2=(0,0,1).
$$
Both annihilate the phase. For a gauge vector with this phase the three entries $h(L_a,L_b)$ must lie in the span of $(\partial_i g)(L_a,L_b)$ for $i=z,\mu$. The code orthonormalizes the two columns using $J^{-1}$ as a Hermitian form, performs the bilinear tensor pullbacks and computes the Hermitian residual from the span. Concretely, represent a symmetric matrix by $(A_{11},\sqrt{2}A_{12},A_{22})$. For the two derivative vectors $a,b$ and the perturbation vector $d$ the residual norm is $|(a\times b)\cdot d|/\|a\times b\|$, using the bilinear cross and dot products. A nonzero value is a bulk obstruction to pure gauge.

The obstruction even permits arbitrary time dependence of a putative gauge generator. Project the generator to the angular Fourier sector $(m,0)$, which commutes with the background Lie derivative map. Before normalizing the directions, replace $\omega_v$ by the operator $i\partial_v$. Then $L_a^I\partial_I X=0$ identically in this sector. In the three rows of the Lie derivative, only the two columns $(\partial_i g)(L_a,L_b)$ acting on $X^i$ survive. Their coefficients are commuting polynomials in $\partial_v$. Taking the bilinear cross product of the columns and contracting it with the three rows therefore gives zero for every pure gauge. On a mode, $i\partial_v$ evaluates to $\omega_v$. The change to the normalized frame preserves the vanishing test.

[indicators.csv](indicators.csv) checks the saved rotating solutions at 49 Gauss–Legendre angles and 15 exterior radii from $0.253$ to $0.977$, plus $z=0$. For both signs of $\tau=0.1$ and $K=3,\ldots,8$ the normalized orbit signals exceed $0.11$ and the response ratios exceed $0.88$. The exterior Einstein residuals on these samples are below $9\,10^{-9}$, with Ward residuals below $2.1\,10^{-6}$. The horizon check is weaker and reaches $1.6\,10^{-3}$ for $K=3$ at positive amplitude. For $K=4$ it is below $1.8\,10^{-5}$ on both backgrounds. These tests address gauge contamination and boundary conservation. They do not prove existence or spectral completeness. The integrated charges vanish trivially by $\psi$ integration when $K\ne0$, so this diagnostic is skipped.

## Independent reflecting-boundary test

Set $x=1-z$, $\bar g=x^2g$, $\gamma=\bar g|_{\partial}$ and $n=\bar g^{-1}dx$. Here $|n|^2=1$ at the boundary. The perturbation ansatz $h=x^2 H$ fixes the conformal metric and its source-dependent lower coefficients. At $x=0$, in the chosen representative, the state-dependent Fefferman–Graham variation is proportional to
$$
T_{ij}=H_{ij}+\tfrac14\gamma_{ij} H_{ab}n^an^b,
$$
where $i,j$ are tangential. To see the correction, take a local generator $X=x^5\xi$. It shifts $H_{nn}$ by $8\,dx(\xi)$ and $H_{ij}$ by $-2\gamma_{ij}\,dx(\xi)$. Removing the normal components thus gives exactly the tensor above. Changing to a geodesic defining function with the same representative has unit leading ratio. Source-dependent anomaly and local terms have zero variation at fixed source. The four-dimensional boundary Ward identities then require $\operatorname{tr}_\gamma T=0$ and $D^iT_{ij}=0$ as in [de Haro, Skenderis and Solodukhin, sections 2–3](https://arxiv.org/pdf/hep-th/0002230#page=10).

**stress** is the peak tangential $T$ norm divided by the peak boundary $H$ norm. **bdy_trace** and **ward** are the peak trace and divergence divided by the peak $T$ norm. The boundary observer is dual to the normalized form $dv$ in $\gamma$. **bdy_lorenz** tests the leading gauge coefficient $H_{nb}+(dx)_b\operatorname{tr}_{\bar g}H$, divided by the peak $H$ norm. **charge** is the largest absolute normalized integral of $\sqrt{-\gamma}\, T^v{}_K$ over $\mu$ for $K=v,\psi,\phi$, using 40-point Gauss–Legendre quadrature. Each is divided by peak $T$ times the integral of the corresponding contraction norm against the same measure. Conservation forces these three integrals to vanish at nonzero frequency. Pure gauges with vanishing boundary response have undefined normalized Ward tests.

## Independent physical and gauge controls

[controls.py](controls.py) solves a separate radial problem. With $r=1/x$ and $F=1+r^2-2/r^2$, use Schwarzschild–AdS$_5$ in advanced time,
$$
g=-Fdv^2+2dv\,dr+r^2(\eta^2+\sigma),\quad
\eta=d\psi+\tfrac{\mu}{2}d\phi,\quad
\sigma=\tfrac14\left(\frac{d\mu^2}{1-\mu^2}+(1-\mu^2)d\phi^2\right).
$$
For $h=r^2u(r)e^{\lambda v}(\eta^2-\sigma/2)$, the angular tensor equation is
$$
F u''+(F'+3F/r+2\lambda)u'+(3\lambda/r-8/r^2)u=0 .
$$
Set $u=x^4U$, $A=1+x^2-2x^4$. Now with primes denoting $x$ derivatives, solve
$$
xA U''+(5A+xA'-2x\lambda)U'-(32x^3+5\lambda)U=0 .
$$
Smoothness at both endpoints is imposed using the degenerate endpoint equations. At 32 and 44 Chebyshev nodes the first oscillatory damped root is $\omega=i\lambda\simeq 5.7965965274-2.1659941570i$. At 44 nodes the independent five-dimensional Einstein check including the horizon is below $10^{-9}$ and **orbit** is about $0.866$. The pure gauge $X=x^5(\partial_z+\partial_\psi)e^{\lambda v}$ also satisfies the Einstein check but its orbit signal and stress vanish to roundoff. The script verifies invariance of the bulk gauge subtraction and of $T$ when this pure gauge is added to the physical control.

The rotating gauge control uses $X=x^5(1-\mu^2)^2(\partial_z+\partial_\psi)e^{-i\omega_v v+8i\psi}$ with $\omega_v=-1.3+0.1i$. Its direct Einstein residual is below $10^{-12}$ and its orbit and boundary stress signals both fall below $10^{-12}$.

## Reproduction

From this directory with NumPy, SciPy, mpmath and the sibling background archives installed, run

~~~sh
python3 -B controls.py
python3 -B odd.py
python3 -B odd_multi.py
python3 -B indicators.py
~~~

The first command runs the analytic controls. The next two regenerate the tables and the saved order-20 deformed modes. The final command checks the saved odd modes and the real-axis rotating archives from the sibling frequency calculation. To inspect an archived odd mode directly, run

~~~python
from odd_multi import HERE
from sweep import read
from filter_mode import report, orbit_signal
m = read(HERE / "odd_0.1.npz")
print(m.om, report(m, z=[.3, .6, .9]), orbit_signal(m))
~~~
