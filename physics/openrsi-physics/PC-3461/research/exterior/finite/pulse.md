# A source-preserving gravitational pulse

A [stationary test](../fixedsource/README.md) finds that the horizon family tangent fails when the boundary is frozen. A different question is whether there are genuine gravitational perturbations of these exteriors that do preserve the boundary. Here we give constrained initial data and a short-time numerical evolution. The example is local in time. It probes neither late-time behavior nor reflection at the AdS boundary.

## Data on a stationary slice

Use the [numerical exterior](README.md), with coordinates $(t,\psi,\phi,u,\mu)$. Write $i,j$ for the two base indices, $A,B$ for the two rotations, $\gamma=h\oplus M$ for the four-dimensional spatial metric and $\beta^A=(W,V)$ for the shifts. Use $K=(\dot\gamma-\mathcal L_\beta\gamma)/(2N)$, with $N$ the physical ADM lapse. Stationarity gives $K_{iA}=-M_{AB}\partial_i\beta^B/(2N)$ and zero diagonal blocks. The trace is zero.

Set $\delta\gamma=0$ and prescribe $P=\delta K$ with only the symmetric mixed block
$$
 \sqrt{\det\gamma}\,P^i{}_A
    =\varepsilon^{ij}\partial_j f_A,\qquad
 f_A=\frac{\partial\mathcal F}{\partial\beta^A}(\beta),\qquad
 \varepsilon^{u\mu}=1.
$$
Use a smooth function of the two shifts with small compact support in a patch where their Jacobian is nonsingular, extending the data by zero outside the patch. Then the perturbation is trace-free. For the momentum constraint the base divergence vanishes by the block structure and invariance. The angular divergence is the divergence of a curl divided by the volume density. For the Hamiltonian constraint $K:P$ is proportional to
$\varepsilon^{ij}\partial_i\beta^A\partial_j\beta^B\mathcal F_{,AB}=0$.
No term from the cosmological constant varies. The initial charge and source variations at both ends vanish.

This construction has a local test for a physical perturbation. Average a putative gauge vector over the torus and decompose it into normal part $f$ and spatial part $X$. Vanishing of the induced metric perturbation gives $X^i\partial_iM_{AB}=0$. Where $d(M_{\psi\psi},M_{\psi\phi})$ has rank two, $X^i=0$. The mixed equations now give $dX^A=(f/N)d\beta^A$. Taking one more exterior derivative and using rank two of $d\beta$ forces $f/N$ constant. Such a vector along the slice is a linear combination of the stationary and rotational Killing fields, which induces zero change of extrinsic curvature. A nonzero $P$ there excludes this possibility. Both rank tests hold at the center in the numerical metrics.

For compact data only the momentum Hessian contributes to the ADM Hamiltonian at this instant. In the [canonical-energy convention](https://arxiv.org/pdf/1501.02522#page=9), suppressing $1/(16\pi G_5)$ and the angular volume $(2\pi)^2$, the initial quadratic form is
$$
 2\int N\sqrt{\det\gamma}\,P_{ab}P^{ab}\,du\,d\mu>0 .
$$
Indeed the lapse multiplies $(\pi^{ab}\pi_{ab}-(\mathrm{tr}\pi)^2/3)/\sqrt{\det\gamma}$, $\delta\pi^{ab}=\sqrt{\det\gamma}P^{ab}$ and the shift term is linear in momentum. No boundary terms occur. Positivity on this subset says nothing about the infimum over general perturbations.

[packet.py](packet.py) centers the data at $z=0.72,\mu=0.70$ and uses $L=\operatorname{diag}(1/0.20,1/0.103)(\partial\beta/\partial(u,\mu))^{-1}$ evaluated there. For the numerical initial data $\mathcal F=(1-|L(\beta-\beta_0)|^2)_+^{12}/24$, of finite differentiability, gives a $C^9$ momentum. Scale to unit sampled maximum of $|P|_\gamma$. The displayed energy at $\tau=0.25$ is about $0.02510358$ in these units. The overall perturbation amplitude is infinitesimal.

## Time evolution and boundary condition

Use a transverse traceless metric variation $H$ with $H(0)=0$. Initially $\partial_t H_{ab}=2NP_{ab}$ on spatial indices. Complete the initial velocity by $\partial_t H_{ta}=\beta^A\partial_t H_{Aa}$ and $\partial_t H_{tt}=0$, so its contraction with the future normal vanishes. The linearized constraints ensure the differentiated gauge condition on an exact vacuum background. The reduced equation is
$$
 \nabla^c\nabla_c H_{ab}+2R_{acbd}H^{cd}=0 .
$$
This follows by varying $\mathrm{Ric}+4g$ in transverse traceless gauge. The Ricci curvature term in the Lichnerowicz operator cancels $4H$. See also the [Lorenz gauge wave equation](https://arxiv.org/pdf/2108.06344#page=1) for a Ricci-flat background. We check the full unreduced linearized equations separately.

The source condition is zero variation of the leading conformal metric, in the same frame as the stationary solution. Before the wave reaches the ends, finite propagation imposes this condition by leaving zero data on a neighborhood of each end. In the continuum the local solution can be extended by zero there. This construction is conditional on a genuine background, as the computed Einstein residual is small and nonzero.

[tensor_wave.py](tensor_wave.py) evolves all fifteen entries with the two angular derivatives zero, including connection terms. It uses Fourier differentiation in the box $|u-u_0|<0.48$, $|\mu-0.70|<0.24$ and fourth-order Runge–Kutta. Periodic numerical boundaries are used only outside the expected causal support. The speed in each coordinate direction is bounded by $N\sqrt{h^{ii}}$ for null curves. Using the sampled maximum of each speed and the sampled initial clearance reduced by one grid cell gives a first possible edge time around $0.043$. This is a numerical guard, with no interval enclosure. The run ends at $t=0.016$ in the solver time. The largest sampled edge component on the finest mesh is below $6\times10^{-16}$.

The observable $S=M_{\phi\phi}$ is compared at fixed $M_{\psi\psi},M_{\psi\phi}$. In practice solve $\partial_i M_{\psi A}\,v^i=H_{\psi A}$, then compute $\delta S=H_{\phi\phi}-v^i\partial_i M_{\phi\phi}$. This removes an arbitrary infinitesimal torus-invariant coordinate displacement. The observable vanishes initially.

## Checks

At the final time [pulse_scan.py](pulse_scan.py) differentiates the coordinate formula for all of $\mathrm{Ric}+4g$ by complex step, using the evolved first and second metric derivatives. The following are component maxima in the chosen coordinates and the signed center value, all for the same $\tau=0.25$ background.

| Spatial grid | Steps | Divergence | Linearized Einstein residual | Center $\delta S$ |
|---|---:|---:|---:|---:|
| 48² | 16 | $3.5\,10^{-5}$ | $8.3\,10^{-3}$ | 0.00035655258 |
| 96² | 32 | $4.9\,10^{-8}$ | $2.2\,10^{-5}$ | 0.00035655040 |
| 144² | 48 | $8.8\,10^{-10}$ | $6.0\,10^{-7}$ | 0.00035655021 |
| 192² | 64 | $5.0\,10^{-11}$ | $4.6\,10^{-8}$ | 0.00035655018 |

The center changes by less than $10^{-11}$ on switching background resolution at 144². [pulse.csv](pulse.csv) includes the other amplitudes and [fine25_pulse.npz](fine25_pulse.npz) gives the full sampled final response. The data support short-time linearized evolution with a fixed source. They do not test quasinormal frequencies, boundary reflections, growth over many crossing times, or stability.
