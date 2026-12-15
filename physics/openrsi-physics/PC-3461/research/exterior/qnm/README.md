# Global gravitational modes on the deformed-boundary exteriors

**14 December 2026 · Numerical evidence for a linear instability**

**Follow-up on biaxial modes.** A [low-frequency search](../qnm_invariant/README.md) found an additional slowly growing mode in the sector preserving both rotations. It is present on Kerr and the three deformed exteriors. The damped modes listed below are a separate sample.

With the conformal boundary metric held fixed and the future extremal horizon ingoing, the [finite-amplitude exterior candidates](../finite/README.md) admit numerically growing gravitational perturbations. One of the fastest growing examples in this search has $(m_\psi,m_\phi)=(8,0)$ and $\tau=+0.10$. In mean boundary time $T$, with dependence $e^{-i\omega T}$, we obtain
$$
 \omega\simeq 9.086598+0.018263i,\qquad
 |h|\propto e^{T/54.75}.
$$
The positive imaginary part is the growth rate. In this frame the horizon threshold is $8Q/C=9.3189324$. The real part is below the threshold, consistent with a superradiant instability. The corresponding **Kerr control also grows**, at $9.08718649+0.01826878i$. The data show persistence of a rotational instability under deformation. They give no reason to attribute its origin to the new near-horizon branch.

![Growing rotating and damped biaxial frequencies on the positive 0.10 exterior](spectrum.png)

[Growing modes and independent residual checks](growing.csv) · [Damped modes and Kerr references](damped.csv) · [Saved eigenfunctions](modes/) · [Reproduction](#reproduction)

## Results

We used the reflection-symmetric $n=1$ family with $G'(0)=0$, $\tau=(G'''/G)'(0)$ and $\mathrm{Ric}=-4g$. Each amplitude has its own [stationary deformed source](../outward/README.md). The variation of that source is zero in each spectral problem. Comparing different amplitudes compares different fixed boundary metrics. The background solver uses near-horizon data and outward integration. The independent elliptic exterior calculation supports the positive-amplitude sources. Negative amplitude supplies a separate outward control.

Selected rotating roots with $m_\phi=0$ are below. All digits here describe numerical estimates. The last column gives the imaginary part at larger amplitude for the three sectors checked there.

| $m_\psi$ | $\omega$ at $\tau=+0.10$ | $\omega$ at $\tau=-0.10$ | $\operatorname{Im}\omega$ at $\tau=+0.25$ |
|---:|---:|---:|---:|
| 4  | $4.654441+0.001677i$ | $4.654684+0.001682i$ | — |
| 6  | $6.912773+0.013332i$ | $6.913030+0.013347i$ | — |
| 8  | $9.086598+0.018263i$ | $9.086834+0.018265i$ | 0.018238 |
| 10 | $11.211686+0.013921i$ | $11.211842+0.013917i$ | 0.013901 |
| 12 | $13.309138+0.007819i$ | $13.309161+0.007880i$ | 0.007621 |
| 14 | $15.387422+0.003771i$ | $15.387095+0.003771i$ | — |
| 16 | $17.451021+0.001598i$ | $17.450270+0.001598i$ | — |

The two biaxial sectors are even and odd under $(\mu,\phi)\mapsto(-\mu,-\phi)$. We tracked **19 damped candidates at each sign of 0.10**, all at $m_\psi=m_\phi=0$. The least damped of these is odd. The [separate finer calculation](../qnm_alternate/README.md) gives $2.01491572-0.10636499i$ at positive amplitude and $2.01493209-0.10641301i$ at negative amplitude. The continuation of the homogeneous Kerr squashing mode gives $5.288316-3.704931i$ and $5.288067-3.704095i$, respectively. The label $j$ in [damped.csv](damped.csv) denotes the Kerr seed. It ceases to be an exact quantum number under deformation. Complex conjugation of the metric gives partners $(-\bar\omega,-m_\psi,-m_\phi)$.

This is a targeted calculation on the **whole radial domain**. It does not exhaust overtones, the other angular representations, modes at zero horizon frequency, possible cuts of the extremal resolvent or purely imaginary damped frequencies. In particular it gives no exclusion of biaxial growth, no maximum over all growth rates and no nonlinear endpoint. The backgrounds and eigenmodes are numerical. There is no continuum error bound or Lean verification.

## How the modes were obtained

1. **Stationary geometry and time.** [Gaussian-null data and checks](../qnm_ingoing/README.md) supply $(g,\partial g,\partial^2g)$ in $(v,z,\mu,\psi,\phi)$ with $z=\rho/(\rho+A)$, $g_{v\rho}=1$, and $\partial_v$ the horizon generator. We use $A=4$ or $3.6$. In the representative with unit Hopf fibre, let $C,Q$ be the mean lapse and mean Hopf shift. Then $\partial_T=(\partial_v-Q\partial_\psi)/C$. A mode $e^{-i\omega_v v+2iK\psi}$ has $\omega_v=C\omega-2KQ$. The superradiant range quoted here uses this clock and zero mean rotation. We have not computed a separate energy flux.
2. **Metric equations.** [pencil.py](pencil.py) projects all 15 components of $\nabla^2 h_{ab}+2R_{acbd}h^{cd}=0$, intended for transverse traceless $h$. The [wave kernel](../finite/tensor_wave.py) includes all connection and curvature terms. The eigenproblem alone admits gauge and constraint modes. We separately test the trace, the Lorenz condition $\nabla^a h_{ab}-\tfrac12\nabla_b h^a{}_a=0$, and the full unreduced $\delta\mathrm{Ric}+4h$. Some runs add a multiple of $g_{ab}\mathrm{tr}(h)$ to the reduced wave equation as a check.
3. **Reflecting end.** Put $w=1-z$ and $h=w^2 H$ in the regular compact coordinates. The variation of $w^2g$ is $w^4 H$, with zero source and the normalizable leading power in five bulk dimensions. The source-dependent logarithmic coefficient does not vary. Bounded spectral approximation for $H$ at the conformal end selects this falloff. The last Radau panel excludes $z=1$. We evaluate its limiting response there separately, including the radial gauge correction in the [boundary stress and conservation tests](../qnm_alternate/README.md). The background has a short extrapolation beyond $\rho=10^6$.
4. **Ingoing end.** In advanced coordinates the outgoing extremal branch carries $\exp(-2i\omega_v\Gamma/\rho)$ with $\Gamma>0$. For growth it diverges on the real ray and is excluded by boundedness. A damped outgoing solution can be flat at the real horizon. For damped modes we deform the initial ray to $z\propto1-i\kappa$ with $\operatorname{Im}\omega_v+\kappa\operatorname{Re}\omega_v>0$ so that the unwanted exponential diverges. The path returns to the real axis inside the horizon Taylor patch. We impose the regular limiting wave rows at $z=0$ and vary the contour. See the [leading-phase argument and limitations](../qnm_ingoing/README.md#choosing-the-retarded-horizon-branch).
5. **Regular angular fields.** Write $q=1-\mu^2$, $\eta=d\psi+\mu\,d\phi/2$. In the real coframe $(dv,dz,\eta,d\mu/\sqrt q,\sqrt q\,d\phi)$ use scalar, vector and shear combinations proportional to $P_j,\sqrt q P'_j,qP''_j$. For $K\ge2$, [charged.py](charged.py) uses circular forms $(d\mu/\sqrt q\pm i\sqrt q\,d\phi)/\sqrt 2$ with weights $\pm1$. A tensor of total circular weight $s$ uses $q^{u/2}P_{j-u}^{(u,u)}(\mu)$ for $u=|K-s|$, $j\ge u$. In the north rod chart $\psi_N=\psi+\phi/2$, the phase contributes $e^{-iK\phi}$ and each positive circular form supplies $e^{i\phi}$ times a smooth Cartesian form to leading order. Both signs reverse at the south rod. This gives the required powers. We use $j=K-2,K,\ldots,J$ in this reflection sector, retaining every tensor component allowed at each degree. At Kerr, $j=K-2$ isolates one physical helicity. The corresponding separated Kerr problem is related to [Murata, equations (3.15)–(3.23)](https://arxiv.org/pdf/0812.0718#page=10).
6. **Frequency search.** The advanced chart has $g^{vv}=0$. After substituting both Fourier derivatives the system is linear in $\omega_v$. We project by Gauss quadrature, collocate on Chebyshev panels, share interface values and match $\partial_zH$. [panels.py](panels.py) eliminates panel interiors and solves for interface values by a Schur complement in shifted inverse Arnoldi iteration. We use Kerr targets from [neutral searches](roots.py) and the [separated rotating problem](../qnm_kerr/charged.md), then change grid, contour and, where available, background degree. The [two-panel implementation](contour.py) supplies another discretization for selected tests.

## What survived verification

The [independent residual code](../qnm_ingoing/charged_check.py) rebuilds the two Fourier derivatives, differentiates the coordinate Ricci formula and evaluates all 15 Einstein equations away from the collocation nodes and also at the horizon. Positive norms use the observer frame defined in [filter_mode.py](../qnm_alternate/filter_mode.py), using the metric at $\operatorname{Re}z$ for the norm on a complex segment. The equations use the actual complex point. The reported residual is the peak frame norm divided by the peak mode norm on that mesh. Horizon ratios use horizon peaks alone. For the boundary Ward identity the denominator is the peak boundary stress.

A gauge test restricts $h$ to the two Killing directions $2K\partial_v+\omega_v\partial_\psi,\partial_\phi$ annihilating the Fourier phase. A pure gauge variation there lies in the span of the $z,\mu$ derivatives of the restricted background. Projection transverse to that span gives a nonzero [orbit signal](../qnm_alternate/README.md) on every selected mode. A constructed rotating pure gauge passes the Einstein test but has negligible orbit and stress signals. This distinction matters because an eigenvalue of the reduced wave operator by itself says little about physical growth.

- **Best rotating checks.** At both signs of 0.10 and $m_\psi=6,8,\ldots,16$, the [saved-mode audit](growing.csv) on 43 angular nodes and 13 shifted samples per panel gives bulk Einstein residuals below $8.2\,10^{-7}$, horizon residuals below $8.5\,10^{-7}$, Lorenz residuals below $9.1\,10^{-9}$ and boundary Ward residuals below $1.7\,10^{-6}$. The orbit signal exceeds 0.076. Frequency changes from the selected value stay below $3.1\,10^{-9}$. For $m_\psi=8$ and positive amplitude the sampled Einstein residual is $4.5\,10^{-7}$.
- **Shape comparison.** [profiles.py](profiles.py) fixes one complex amplitude by matching the normalizable boundary stress alone. Between the real and bent contours the [relative differences](profiles.csv) across both signs and $K=3,\ldots,8$ are below $5\,10^{-8}$ in stress, $1.3\,10^{-7}$ in the horizon metric perturbation and $3\,10^{-8}$ in the exterior perturbation. These use the same gauge and clock. No radial fit enters the normalization.
- **Conditioning.** The initial $m_\psi=4$ runs returned plausible frequencies with [unacceptable horizon errors](edge_raw.csv). Even $m_\psi=6$ reached $0.007$ on one refined grid. [balance.py](balance.py) changes tensor units by a constant similarity transformation, multiplying a component by one factor per covariant index from $(B,1/(4B),1,1,1)$ in the coframe, then inverting this transformation on output. The [balanced runs](balanced.csv) recover the frequencies with much smaller defects. The selected $m_\psi=4$ metrics still have Einstein residuals up to $3.8\,10^{-5}$ and some real grids reach about $10^{-3}$. Treat this pair with lower confidence.
- **Larger deformation.** At 0.25 we checked $m_\psi=8,10,12$ using both the original degree-16 exterior and a [new degree-20 integration](large20.csv) with a different horizon Taylor scale and join. The frequency differences are below $4\,10^{-11}$. The second integration has Ward residuals up to $4.5\,10^{-4}$. The [stationary source itself](../outward/README.md) has larger angular errors here. These are secondary candidates.
- **Damped modes.** The maximum change between our two main grids is $1.92\,10^{-6}$. Sampled Einstein and Ward residuals are below $3.9\,10^{-5}$ and $2.1\,10^{-5}$. We omit the more sensitive higher squashing frequency near $8.665-7.638i$ (key j in the script) from the deformed tables. The independent [homogeneous Kerr check](../qnm_kerr/README.md) agrees with the full tensor primary mode to better than $2\,10^{-9}$ in frequency and $2\,10^{-10}$ in the invariant radial profile at panel orders 16, 20 and 24.
- **Rotating Kerr control.** The separated and full tensor Kerr calculations agree within $4.5\,10^{-10}$ on the six sampled $K=3,\ldots,8$ roots. A [separate analytic argument](../qnm_kerr/charged.md) predicts infinitely many growing Kerr poles approaching the superradiant threshold under an explicit condition. [Eight roots](../qnm_kerr/charged_tower.csv) track its spacing for $K=4$. This unrefereed argument relies on separation at Kerr. Its extension to non-Kerr is open.

A residual or frequency change is a consistency test. None of the displayed digits is an interval enclosure. In particular the reported changes do not bound the resolvent of a nonnormal operator. All non-Kerr discretizations share the same horizon data and much of the same tensor code.

## Reproduction

From this directory use Python with NumPy, SciPy and mpmath. Matplotlib is used for the plot and SymPy for the symbolic Kerr controls. The recorded runs used Python 3.9.6, NumPy 2.0.2, SciPy 1.13.1, mpmath 1.3.0, Matplotlib 3.9.4 and SymPy 1.14.0. Leave assertions enabled. Single-thread BLAS worked well. The archive and CSV regeneration commands replace the named outputs.

For a quick check, replay the saved modes, compare shapes, run the gauge controls and compute the principal growing mode afresh on a real grid.

~~~sh
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B verify_modes.py
python3 -B profiles.py
python3 -B ../qnm_alternate/controls.py
python3 -B ../qnm_ingoing/charged_check.py
python3 -B growth.py .1 --n 17 --targets 4
~~~

To inspect a physical metric perturbation in the regular chart use the following code. The arrays contain the complex Fourier amplitudes before taking a real part. The coordinate order is $(v,z,\mu,\psi,\phi)$. The real-axis files allow sampling the full interval $0\le z<1$. The archived bent-contour modes accept points along their segments, including the horizon and the real exterior after the join.

~~~python
from growth import read
m = read("modes/growp4.npz")
print(m.om, m.omega, m.K)   # boundary frequency, corotating frequency, K
h, dh, ddh = m.jet([0., .1, .5, .9], [-.6, 0., .6])
H, dH, ddH = m.jet([1.], [-.6, 0., .6], scaled=True)
~~~

For the full numerical replay start with the archived backgrounds in [outward](../outward/) and [qnm_ingoing](../qnm_ingoing/). The independent Kerr reference files can be regenerated using [the homogeneous checks](../qnm_kerr/README.md) and [rotating checks](../qnm_kerr/charged.md). Each script below runs in a separate Python process because the outward solver has its own module named contour.

~~~sh
mkdir -p modes
python3 -B sweep.py --tau 0 --n 15 --angle 1.8 > control.csv
python3 -B sweep.py --tau .1 --J 15 --n 15 --angle 1.8 --save mode_ > plus.csv
python3 -B sweep.py --tau -.1 --J 15 --n 15 --angle 1.8 > minus.csv
python3 -B sweep.py --tau .1 --J 11 --n 13 --angle 1.4 --degree 20 --fix .5 > plus_coarse.csv
python3 -B sweep.py --tau -.1 --J 11 --n 13 --angle 1.4 --degree 20 --fix .5 > minus_coarse.csv
python3 -B growth.py 0 --n 19 --extra 0 > growing_kerr.csv
python3 -B growth.py .1 --n 17 --save growp > growing_plus.csv
python3 -B growth.py -.1 --n 17 --save growm > growing_minus.csv
python3 -B growth.py .1 --n 15 --extra 10 --k -.8 --degree 20 --fix .5 --scale 3.6 > growing_plus_alt.csv
python3 -B growth.py -.1 --n 15 --extra 10 --k -.8 --degree 20 --fix .5 --scale 3.6 > growing_minus_alt.csv
python3 -B growth.py .25 --n 17 --extra 14 --targets 4 5 6 > growing_large.csv
python3 -B growth.py .25 --n 16 --k -.75 --extra 18 --fix .5 --scale 3.6 --targets 4 5 6 > growing_large_alt.csv
python3 -B rotation_refine.py .1 4 3 5 6 7 8 > refined_plus.csv
python3 -B rotation_refine.py -.1 4 3 5 6 7 8 > refined_minus.csv
python3 -B rotation_refine.py .25 4 5 6 > refined_large.csv
python3 -B balance.py > balanced.csv
python3 -B large_background.py
python3 -B check_large.py > large20.csv
python3 -B verify_modes.py
python3 -B profiles.py > profiles.csv
python3 -B plot_modes.py
~~~

In [growing.csv](growing.csv) the reported frequency is from the balanced bent run at degree 28 for $K=2,3$ and the refined bent run for higher $K$. The column **max_delta** is the maximum complex distance to that frequency among the comparison runs for that background, including the real-axis solve. It excludes the failed unbalanced $K=2$ trials from [edge.py](edge.py). The additional diagnostics headed **audit** are recomputed from the indicated archive. In the raw tables **outer** means all but the first two panels, so its radial range depends on the mesh. In [damped.csv](damped.csv) the change is between the two angular and radial resolutions. The raw tables carry the full solver precision to permit comparisons across machines.
