# Evolution and end conditions for the reconstructed modes

Both certified angular sectors admit horizon-smooth solutions of the reduced equation that lift by [the metric formulas](hertz.md). What one can do with a given packet depends on its initial projections and on the timelike end.

| Radial problem | Result for the original nonnegative compact packet |
|---|---|
| Cauchy development | Unique smooth solution in its domain of dependence |
| Explicit continuation allowing flux | Smooth at every finite future horizon time and in radial $L^2$ on each Poincaré slice |
| Instantaneous fixed real reflecting phase | No $L^2$ continuation of this packet past first contact under the Green identity in §3 |
| Dirichlet condition on the reduced variable at a finite cutoff | Well-posed evolution with an exponentially growing projection |

The obstruction concerns the **unfiltered** nonnegative packet. It does not apply to [special data chosen to remove the high-growth projections](reflecting.md). No end condition here is derived from a black-hole exterior.

## 1. Neutral wave and regular reconstruction

Use $r=R>0$, $z=1/r$ and $v=T-z$ with the ingoing angular shear. In both sectors $k\cdot m=0$, even for the angle-dependent solution. Write $\lambda=-1/4-\beta^2$ with $\beta>0$. The arguments below work for every such $\lambda$.

With the ingoing null leg of [Hollands and Ishibashi, (67), (75)](https://arxiv.org/pdf/1408.0801#page=22), the radial Hertz equation has charge $2i$ and potential $-r\,dT$,

$$
-r^{-2}\psi_{TT}+\partial_r(r^2\psi_r)+4r^{-1}\psi_T-\lambda\psi=0.
$$

Set $J=r^2\psi$ and from now on differentiate in $r$ at fixed $v$. This gives $2J_{rv}+r^2J_{rr}-2rJ_r+(2-\lambda)J=0$. Two radial derivatives give the neutral Klein–Gordon equation for $f=J_{rr}$,

$$
 2f_{rv}+\partial_r(r^2 f_r)-\lambda f=0
 \qquad\Longleftrightarrow\qquad
 f_{TT}-f_{zz}+\lambda f/z^2=0.
$$

Conversely set

$$
 F=(2f_v+r^2 f_r)/\lambda,\qquad
 J=(2rF-r^2 f-2F_v)/(2-\lambda).
$$

The neutral equation gives $F_r=f$. Differentiating $J$ then yields $J_r=F$, which verifies the lifted equation. The excluded values $0,2$ do not occur. Smooth $f$ in $(v,r)$ gives smooth reconstruction coefficients without dividing by $r$. This comparison identifies conventions. The [reconstruction proof](hertz.md) uses the vacuum equations directly.

## 2. The packet and one open continuation

Use the [negative-energy packet](energy.md)

$$
 f_0(z)=\sqrt z\,g(\log z),\qquad f_1(z)=\partial_T f(0,z)=0,\quad
 g=\rho*\left[\mathbf 1_{[-80,80]}(w)\cos(\pi w/160)\right],
$$

where $\rho$ is proportional to $\exp[-1/(1-w^2)]$ on $(-1,1)$, zero elsewhere and normalized to have integral one. Thus $f_0\ge0$ is smooth with support $[a,b]=[e^{-81},e^{81}]$. Finite propagation determines the wave for $0\le T<z$ from initial data alone. Taking the empty region next to the timelike end to have no incoming wave before first contact gives the common continuation for $v<a$. At $0\le T<a$ the packet stays a positive distance from both ends of the half-line.

### Green function

For $T>0$ put

$$
 \xi=\frac{z^2+y^2-T^2}{2zy},\qquad
 G(T,z,y)=\tfrac12\,\mathbf 1_{T>|z-y|}\,p(\xi),\qquad
 f(T,z)=\partial_T\!\int_0^\infty G f_0(y)\,dy+
                     \int_0^\infty G f_1(y)\,dy .
$$

Use the [Legendre equation](https://dlmf.nist.gov/14.2#E1) solution regular at $\xi=1$ with $p(1)=1$. For $-1<\xi\le1$ it is the [Ferrers function](https://dlmf.nist.gov/14.3#E1)

$$
 p(\xi)={}_2F_1(\tfrac12+i\beta,\tfrac12-i\beta;1;(1-\xi)/2).
$$

Near $\xi=-1$ the local form is $A(\xi)\log|1+\xi|+B(\xi)$ with real analytic $A,B$. Continue using the same real coefficients, equivalently averaging the two analytic continuations around the logarithmic branch point. Other choices may add a multiple of the regular solution at $-1$ on the far side. This choice allows boundary flux.

**Verification.** The identities $z^2(\xi_T^2-\xi_z^2)=1-\xi^2$ and $z^2(\xi_{TT}-\xi_{zz})=-2\xi$ reduce the wave operator acting on $p$ to $z^{-2}(((1-\xi^2)p')'+\lambda p)$. The logarithm is locally integrable, and the left and right limits of $(1-\xi^2)p'$ agree at $-1$. Hence the distributional equation has no extra source there. At the direct front $\xi=1$ the factor $1-\xi^2$ kills the delta function from the step, and the regular solution has finite derivative. At fixed $z>0$ the short-time integral against either datum is $T f_i(z)+O(T^3)$ by Taylor expansion at $p(1)=1$. This gives the correct initial conditions.

For $T,z>0$ the fronts in the interior $y>0$ are transverse in the integration variable. Near a logarithmic front use $1+\xi$ as integration variable to place the singularity at a fixed point against a smooth compactly supported coefficient. This proves smooth dependence after integration. The time derivative in the formula is taken **after** integrating or changing variable.

**Future horizon.** At fixed $v$ we have $\xi=-v/y+r(y^2-v^2)/(2y)$. For sufficiently small positive $r$ the characteristic step is $\mathbf 1_{v>-y}$. These expressions extend smoothly in $r$ through zero after integration, since the only possible fronts there are $y=\pm v$ with $y\ge a>0$. The distributional equation extends in regular coordinates by the same identities. This works near every finite horizon time. The angular shear produces no logarithmic phase since $k\cdot m=0$.

**Timelike end.** As $z\to0$ with $T$ in a compact subinterval of $T>0$, substitute $y=z\xi+\sqrt{T^2+z^2(\xi^2-1)}$ in the integral. The Jacobian is $zy/\sqrt{T^2+z^2(\xi^2-1)}$. All fixed $T$ and $z\partial_z$ derivatives of the smooth factor, including the Jacobian, are $O(z)$ on the support. The interval in $\xi$ lies in $[-C/z,1]$. Since $p=O(|\xi|^{-1/2})$ at $-\infty$ by the distinct indicial powers there, the integral and its indicated derivatives are $O(\sqrt z)$. The wave has compact support toward $z=\infty$ on each finite slice and belongs to $L^2(dz)$. Setting $w=\log z$, $q=f/\sqrt z$ gives $q_{ww}+\beta^2 q=e^{2w}q_{TT}$. Variation of constants at $w\to-\infty$ yields

$$
 f=\sqrt z\{A(T)\cos(\beta\log z)+B(T)\sin(\beta\log z)+O(z^2)\}
$$

with the same order of remainder in braces for the first log derivative and fixed time derivatives. Thus $f,F/r,J/r^2=O(\sqrt z)$ in the reconstructed coframe. The radial symplectic pairing is finite. For two fields the end Wronskian $f\tilde f_z-\tilde f f_z$ tends to $\beta(A\tilde B-B\tilde A)$. The continuation does not impose its vanishing. In general the bare integral of $f_z^2+\lambda f^2/z^2$ has an oscillating endpoint contribution. Its leading integrand in $w$ is $(q q_w+q^2/2)_w$ for the leading sinusoid. The negative compact-data energy calculation before contact does not imply conservation with an open end.

## 3. Reflecting phase and its obstruction

Fixing a time-independent real line for $(A,B)$ kills the Wronskian. It also breaks continuous scaling since $z\mapsto cz$ rotates the line by $\beta\log c$. The following result concerns only this end prescription.

Consider $H=-\partial_z^2+\lambda/z^2$. For any $\kappa>0$ the field

$$
 f_\kappa=e^{\kappa T}\sqrt z\,K_{i\beta}(\kappa z)
$$

solves the equation and its radial part belongs to $L^2(dz)$. Near zero the Bessel factor is $\operatorname{Re}[\Gamma(i\beta)(\kappa z/2)^{-i\beta}]+O(z^2)$ by the [connection identity](https://dlmf.nist.gov/10.27#E4) and [power series](https://dlmf.nist.gov/10.25#E2). For each fixed real line the allowed rates therefore include $\kappa_n=\kappa_0 e^{\pi n/\beta}$ for all integer $n$. The radial operator has eigenvalues $-\kappa_n^2$ without a lower bound. Each such mode has zero symplectic flux against others with that phase. Its bare derivative and potential energy integrals diverge separately.

The growing modes are smooth at the **future** horizon. Factor out $e^{\kappa v}$ and write $t=\kappa/|r|$. On $r>0$ the remaining factor is $|r|^{-1/2}e^t K_{i\beta}(t)$. On $r<0$ choose $\pi |r|^{-1/2}e^{-t}\operatorname{Re} I_{i\beta}(t)$. The [large argument expansions](https://dlmf.nist.gov/10.40) and their differentiated versions give the same jets on both sides, with $c_0=\sqrt{\pi/(2\kappa)}$ and
$c_{j+1}=(\lambda-j(j+1))c_j/[2\kappa(j+1)]$.
Higher derivative estimates follow recursively from the Bessel equation, expanding to sufficiently high order before differentiation. Smoothness here requires no convergence of the Taylor series.

**Failure for the original packet.** Suppose a fixed-phase solution has finite $L^2$ norm and admits projection of its equation by Green's identity against the normalized modes $\varphi_n=C\kappa_n\sqrt z\,K_{i\beta}(\kappa_n z)$. Here $C>0$ is independent of $n$ by scaling. This includes strong solutions with the given asymptotics, the fixed phase and vanishing end term at infinity. Then

$$
 \langle\varphi_n,f(T)\rangle
 =\cosh(\kappa_n T)\langle\varphi_n,f_0\rangle .
$$

For any $T>a$ choose a closed interval inside $(a,\min\{T,b\})$ on which $f_0$ is strictly positive, with right endpoint $d<T$. For large $n$ the large-argument $K$ asymptotics are positive uniformly on $[a,b]$. Since $f_0$ is nonnegative throughout, the initial projection is at least $c\sqrt{\kappa_n}\exp(-\kappa_n d)$ for some $c>0$. At time $T$ the projections diverge as $n\to\infty$, contradicting Cauchy–Schwarz. The same obstruction applies to weak evolutions for which these projections solve the scalar second-order equations. Admitting a single separated growing mode does not yield well-posed reflecting evolution for general compact data.

### Horizon extension for compact data that do evolve

If smooth compact initial data admit a smooth interior evolution with no signal from $z=\infty$, the wave vanishes on $v=v_0<-b$ toward the future by local finite propagation, where $b$ bounds the support. Put $u=T+z$ and $\eta=1/u$. The equation becomes

$$
 f_{\eta v}=\lambda f/(1-\eta v)^2.
$$

For any finite range of $v$ choose $v_0$ also below that range and small $\eta_0>0$. The data on $\eta=\eta_0$ are smooth. Double integration from these two edges gives a unique smooth extension to a rectangle across $\eta=0$ by the convergent Volterra iteration. Since $r=2\eta/(1-\eta v)$, this proves smooth extension across the future horizon without assuming a mode expansion converges there.

## 4. A finite cutoff experiment

Choose $0<z_b<a$ and impose $f(T,z_b)=0$ on $[z_b,\infty)$. The Dirichlet Laplacian plus this bounded potential is self-adjoint and bounded below, giving a well-posed wave evolution. The smooth compact packet belongs to the domain of every power and has negative quadratic form by [the energy estimate](energy.md). Negative spectrum is discrete since the potential goes to zero and is relatively compact with respect to the Dirichlet Laplacian, by local compactness and the uniformly small tail. A lowest eigenfunction can be taken strictly positive by minimizing with its absolute value and applying uniqueness for the second-order ODE. It has positive overlap with the packet.

Consequently the projection on this eigenfunction grows as $\cosh(\kappa T)$ for some $\kappa>0$ in this **cutoff** problem. Equivalently the separated bound states satisfy $K_{i\beta}(\kappa z_b)=0$. The packet has the smooth future extension just proved. A wall on the reduced mode does not fix the entire induced metric, and these growth rates have no interpretation as frequencies of a specified exterior.

## 5. Checks

Run **python3 -B radial.py** in this directory with SymPy, NumPy, SciPy and mpmath. [The script](radial.py) checks the differential identities symbolically. For the numerical eigenvalues near $-0.25046718$ and $-0.25078908$, it checks the Green kernel using [hypergeometric continuation](https://dlmf.nist.gov/15.8), the horizon expansions and the Bessel equation, and locates example wall modes for $z_b=e^{-82}$.

The pre-contact propagation check compares the Green integral against the evolution of $z^s$, $s=1/2+i\pi/160$, whose multiplicative time factor for $T<z$ is

$$
 {}_2F_1((1/2+i\beta-s)/2,(1/2-i\beta-s)/2;1/2;(T/z)^2)
$$

by the wave equation. The packet agrees locally with its real part up to the constant mollifier multiplier. The absolute discrepancy was below $2\cdot10^{-13}$. A second check propagates through the reflected logarithmic front and tests the wave equation for the undifferentiated velocity kernel integrated against $f_0$ on both sides of the future horizon, including $r=0$. In units $v/e^{79},re^{79}$ the finite-difference residual was below $3\cdot10^{-10}$. These numerical checks are separate from the analytic arguments.

## 6. Metric values on the future horizon

[The horizon code](radial_horizon.py) evolves the **original nonnegative packet with the open continuation of §2**. It does not approximate the [specially prepared reflecting data](reflecting.md). Run **python3 -B radial_horizon.py** to regenerate [the 351 sample rows](radial_horizon.csv). The callable **metric(tau, x, v, phi2=0., degree=36, n=160)** returns the real symmetric $5\times5$ perturbation in the smooth horizon coframe $(dv,dr,e^i)$. The angular coframe and phase follow [data.py](data.py), with $\phi^2$ the shear-coordinate angle. The listed slots are $h_{00}=J L$, $h_{0i}=-F Z_i$, $h_{ij}=fY_{ij}$ with the common Fourier phase restored and real part taken, using indices $2,3,4$ for the angular directions. All entries with index $1$ vanish. This is the **regular** coframe at $r=0$. The initial table instead uses a rescaled coframe away from the horizon. Values refer to a fixed normalization of a linearized field and may be multiplied by an arbitrary small constant. Large coordinate values reflect the packet's logarithmic width and the units of $v$. They are not a measurement of instability.

**Differentiating the integral.** Put $s=\log y$, $A(s)=e^{3s/2}g(s)/2$ and
$$
 M(v)=\int_{v>-e^s} A(s)p(-ve^{-s})\,ds.
$$
The three radial coefficients at $r=0$ are exactly $M'$, $2M''/\lambda$ and $-4M'''/[\lambda(2-\lambda)]$. This reduces the calculation to scalar quadrature. For $v\ne0$ split $M$ at $c=\log(2|v|)$. Below the split use the variable $s-\log|v|$ to fix the front at zero. In the $j$-th derivative this replaces $A$ by $v^{-j}\prod_{k=0}^{j-1}(\partial_s-k)A$. Above the split differentiate at fixed $s$ using $(-e^{-s})^j p^{(j)}(-ve^{-s})$. For the moving lower endpoint of the latter piece add

$$
 -v^{-j}\sum_{i=0}^{j-1}
 \left[\prod_{k=i+1}^{j-1}(\partial_s-k)A\right]_{s=c}
 \xi_c^i p^{(i)}(\xi_c),\qquad \xi_c=-ve^{-c}.
$$

This formula follows inductively by Leibniz's rule, including when $A$ vanishes at the split. At $v=0$ only fixed-$s$ derivatives are needed. An independent check evaluates the resulting moments of $g$ by multiplying those of the cosine and mollifier. Composite Gauss quadrature uses fourth powers of the distance parameter on the two sides of the logarithmic singularity. The largest relative change in sampled nonzero $f,F,J$ from 112 to 160 nodes per panel is below $5\cdot10^{-9}$. A separate differentiated integral at $v=e^{79}$ checks all three scaled derivatives within $2\cdot10^{-9}$. These comparisons do not give rigorous bounds on the numerical perturbation or on the error in the angular eigentensor.
