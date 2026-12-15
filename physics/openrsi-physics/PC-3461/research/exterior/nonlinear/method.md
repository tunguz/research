# Nonlinear matching method

The test asks whether one can join a stationary horizon collar to a vacuum exterior with a round global AdS boundary. It uses two numerical approximations with a timelike interface. A smooth match requires the induced metric and its first normal derivative to agree everywhere on that interface. We impose part of these conditions, then evaluate the rest. There is no assertion that the auxiliary boundary problem is uniquely solvable or that its solutions exhaust all possible exteriors.

## 1. Unknowns and boundary conditions

Take the AdS radius to be one, so $\operatorname{Ric}=-4g$. Assume stationarity, two independent rotations, orthogonal transitivity, the spherical period lattice and the reflection symmetry of the two even profiles. Write $u=\log(x-s)$, $z=1-s/x$, $q=1-\mu^2$. Here $s$ is the squared horizon radius of extremal equal-spin Kerr with matching spins, $s=m/(1-3m)$ in the [profile files](axes.md). The exterior coordinate $x$ is a gauge choice away from Kerr. The orbit coordinates are time $t$ and the primitive Hopf chart $\psi,\phi$ of [the input calculation](axes.md).

Use nine unknown functions of $(u,\mu)$ in
$$
 \begin{aligned}
 g={}&-N^2 dt^2
 +b\big[d\psi+H(d\phi+Vdt)+Wdt\big]^2
 +Fq(d\phi+Vdt)^2+h,\\
 h={}& A du^2+2C\,du\,d\mu+B\,d\mu^2/q .
 \end{aligned}
$$
$W,V$ are the two components of the shift. Write $d=s^2(1+2s)$, $\Omega_0=\sqrt{(1+2s)/(2s)}$. The unperturbed co-rotating Kerr values follow from [Durkee and Reall (3.1)–(3.5)](https://arxiv.org/pdf/1012.4805#page=10),
$$
 \begin{aligned}
 A_0&=\frac{x}{4(x+1+2s)}, & B_0=F_0&=\frac x4,
 &b_0&=x+d/x,\\
 N_0^2&=\frac{(x-s)^2(x+1+2s)}{x^2+d},
 & W_0&=\Omega_0\frac{x^2-s^2}{x^2+d},
 &H_0&=\mu/2,\quad V_0=C_0=0 .
 \end{aligned}
$$
The last axis of each saved array is ordered as
$$
 \left(\log(A/A_0),\log(B/B_0),C/A_0,\log(N^2/N_0^2),
 \log(b/b_0),q^{-1}\log(F/B),(H-H_0)/q,W/W_0-1,V/W_0\right).
$$
Fields 3, 7, 9 (one-based) are odd under $\mu\mapsto-\mu$. The others are even. Smooth coefficient functions impose both rod conditions since $F/B=1+O(q)$ and $H=\mu/2+O(q)$. The two ends of the computational domain are as follows.

* **Outer end, $z=1$.** All fields vanish except the constant $W/W_0-1=\omega$. The boundary representative from division by $x$ is the unit Einstein cylinder in a rigidly rotating frame. The transformation $\psi_{\rm static}=\psi+(1+\omega)\Omega_0 t$ removes that rotation. Only leading conformal data are imposed. We do not infer a particular differentiability class at conformal infinity from a finite grid.
* **Inner end, $z=z_c=e^{-D}$.** Prescribe all six Killing inner products and the meridional component of the induced metric after orthogonal projection off the Killing orbits. The two remaining boundary equations set the two components of the DeTurck vector to zero. In particular the radial lapse and angular cross term of the base are free here. The choice $D=3,4,5,6$ moves the cut progressively closer to the horizon without placing a grid point on the singular end.

## 2. Geometry of the inner cut

The inner solution is the [nonlinear Gaussian null series](shoot.md). [shoot_wall.py](shoot_wall.py) divides its metric by four and rescales the time differential by four to obtain the unit-radius chart with $\operatorname{tr}_{\gamma}\partial_\rho\gamma=1$ at the horizon. We take angular resolution 48, radial order 12 and compact radius $\rho/(\rho+1.2)$ for matching. Both $\tau=-6$ and $\tau=4$ use the same procedure. The floating-point inputs approximate the previously certified exact backgrounds.

The comparison Kerr chart has
$$
 \rho_K(x)=\int_s^x\frac{dX}{2\sqrt{X+d/X}},\qquad
 C_K=2\sqrt{2s(1+s)}\left(2/s-1/(1+s)\right).
$$
Its natural ingoing time gives first trace $C_K$. In the trace-one chart choose the graph and time scale
$$
 R(\mu)=C_K\rho_K\big(s/(1-z_c)\big)\,\frac{\Gamma(\mu)}{\Gamma_K},
 \quad \Gamma=G_{\rm warp}/4,\qquad \Gamma_K=\frac{s}{4(1+3s)},
 \qquad \partial_t=\frac{\lambda}{C_K}\partial_v .
$$
Here $\lambda>0$ is unknown. This graph has constant leading near-horizon static radius $\rho/\Gamma$. On Kerr with $\lambda=1$ it recovers the exact constant-$x$ cut. We retain the original volume labels $\mu$ along the affine null geodesics. Neither $R$ nor $x$ is an invariant distance.

For an inner metric with Killing block $G$ let $h$ denote the Schur complement of $G$. The two-dimensional tangent and outward unit conormal to the graph are
$$
 T=(R',1),\qquad n_i=\frac{(1,-R')_i}
 {\sqrt{h^{jk}(1,-R')_j(1,-R')_k}} .
$$
Use $G$ in the common time normalization, and $h(T,T)$ for the meridional data. The latter allows the angular origins on a cut to be adjusted along its interval. The nonzero blocks of extrinsic curvature to compare are
$$
 K_{AB}=\tfrac12 n^i\partial_iG_{AB},\qquad
 K_{\widehat\mu\widehat\mu}
 =-\frac{n_i\left[(R'',0)^i+\Gamma^i_{jk}(h)T^j T^k\right]}{h(T,T)} .
$$
On the outer grid the graph is constant in $u$, so use $R'=R''=0$ in those coordinates. The same increasing-radius normal is used on both sides. In the Killing block compare in the inner orthonormal frame with time normal to the two rotational orbits and first spatial direction $m_\psi/\sqrt b$. These are necessary conditions on any match. In particular
$$
 K_{\widehat\psi\widehat\psi}
 = n(\log\sqrt{g_{\psi\psi}})
$$
tests the **normal derivative of the log Hopf-circle length**. At $\mu=0$ both base cross terms and $R'$ vanish by reflection. [audit.py](audit.py) independently evaluates this scalar with one-sided five-point differences of $\log g_{\psi\psi}$ in log radius on each side. It divides by the corresponding radial proper-distance scale, without using the formula for the connection.

## 3. Exterior equations

We use the [stationary Einstein–DeTurck method of Adam, Kitchen and Wiseman](https://arxiv.org/pdf/1105.6347#page=13). For the metric above the principal symbol is elliptic on the Riemannian two-dimensional base. The reference has the same ansatz. For radial power $p$ the initial fields use the wall values multiplied by $[(1-z)/(1-z_c)]^p$. At the cut the two free components use their leading near-horizon values. The reference uses $\lambda=1,\omega=0$ and stays fixed during the coupled iteration. We compare $p=3,4$. This gauge choice changes the coordinates of the bulk solution.

In [deturck.py](deturck.py) set $J_i=G^{-1}\partial_iG$, $\sigma=\log\sqrt{-\det G}$ and
$$
 Z^k=h^{ij}(\Gamma^k_{ij}(h)-\bar\Gamma^k_{ij}(\bar h))
     +\tfrac12\bar h^{ki}\operatorname{tr}(G^{-1}\partial_i\bar G),
 \qquad \xi^k=Z^k-h^{ki}\partial_i\sigma .
$$
Bars denote reference data. Write $\nabla$ for the connection of $h$. The Killing and base blocks of $\operatorname{Ric}+4g-\mathcal L_\xi g/2$ are
$$
 \begin{aligned}
 E_{AB}&=4G_{AB}
 -\tfrac12\left(\nabla^i\nabla_iG-h^{ij}\partial_iG\,J_j+Z^i\partial_iG\right)_{AB},\\
 E_{ij}&=\operatorname{Ric}_{ij}(h)+4h_{ij}
 -\tfrac14\operatorname{tr}(J_iJ_j)-\tfrac12(\mathcal L_Zh)_{ij}.
 \end{aligned}
$$
This follows by combining the Hessian of $\sigma$ in the [physical equations](gram.md) with the Lie derivative. A separate implementation contracts the [full five-dimensional Christoffels](gram_direct.py), including tests where the trial and reference metrics differ. The physical residual $\operatorname{Ric}+4g$ and $|\xi|_h$ are tested independently. No general no-soliton assumption is used.

## 4. Two extra matching conditions

There is one free normalization $\lambda$ of the time in the inner solution and, under reflection, one rigid angular velocity at the outer boundary. In [balanced.py](balanced.py) solve for both by imposing

1. The Komar integral of $m_\psi$ at the cut equals the sum of the two [horizon charges](gram.md). The other integral vanishes by reflection.
2. The integral in $d\mu$ of $K_{\widehat t\widehat t}$ at the cut agrees on both sides. This component is $-n(\log N)$. The measure is a numerical choice in fixed horizon labels. A pointwise match would imply equality for this weight.

These conditions use $2m+4$ Gauss–Legendre nodes when the angular grid size is $m$. We never prescribe pointwise agreement of $K$ to the Newton solver. Its remaining mismatch is the output of the experiment.

## 5. Numerics and checks

[solve.py](solve.py) interpolates in $1+2\log z/D$ on a Chebyshev–Lobatto grid of degree $n$ and in parity-adapted Chebyshev polynomials at $m$ positive roots of $T_{2m}$. The grid labels $n\times m$ mean $n+1$ radial points and $m$ angular points after reflection. Use $\partial_u=(1-z)\partial_{\log z}$. The nine field equations are imposed at interior radial points. At the wall only the two gauge rows are retained. The Jacobian combines complex-step derivatives of the local equations with the exact scalar second-derivative principal part. A two-by-two Schur complement solves the two extra constraints at each Newton step.

The initial guess at $D=3$ is obtained with the clock and angular velocity fixed to Kerr, followed by the coupled solve. [experiment.py](experiment.py) continues at steps of $1/4$ in $D$ on the $22\times6$ grid. Each reported integer depth is then refined separately. A change of radial reference power at $44\times10$ and a reduction of the collar order to 8 at depth 6 check sensitivity. The smallest inner radius in the main grid is $z_c=e^{-6}$. [deeper.py](deeper.py) separately explores smaller cuts with a secant predictor. Changing the cut changes the auxiliary boundary problem, so successful Newton iteration alone does not identify a single smooth branch.

In [matching.csv](matching.csv) and [deeper.csv](deeper.csv) the columns after the grid settings have the following meanings.

| Columns | Definition |
|---|---|
| clock, omega_relative | $\lambda,\omega$ in the time and rotation conventions above |
| collocation | Largest absolute rescaled equation or gauge residual at the solver nodes |
| ein, xi, det | Largest sampled orthonormal component of $\operatorname{Ric}+4g$, vector length $|\xi|_h$, and largest sampled orthonormal component of $E$, respectively |
| metric | Largest sampled absolute induced-metric difference in the common Killing frame or relative difference of meridional coefficients |
| jump | Largest sampled absolute extrinsic curvature difference over the tested components |
| equator, meridian | Signed $\widehat\psi\widehat\psi$ and $\widehat\mu\widehat\mu$ differences at $\mu=0$ |
| J, drift, dJ | Wall Komar value, max minus min over six radii, and difference at the wall from the required charge |

For the physical residual, [match.py](match.py) uses the $n$ roots of the radial Chebyshev polynomial between solver nodes and 21 equispaced angles in $0\le\mu\le0.995$. The matching norms use 32 equispaced points through $\mu=0.99$. The [figure data](junction.csv) use 100 points through 0.99. Komar drift uses independent 36-point quadrature at six radii from $z_c$ to $\exp(-D/10)$. These are sample maxima and numerical diagnostics. None is an interval bound on a continuum norm.
