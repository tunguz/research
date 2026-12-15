# Finite-amplitude non-Kerr exteriors and perturbations at fixed source

**14 December 2026. Numerical result.** We find stationary vacuum exterior candidates with smooth extremal horizon data and a deformed conformal boundary. The strongest evidence is on the reflection-symmetric $n=1$ branch at $\tau=0.10,0.25$. The calculation determines the full nonlinear source required by the horizon. Imposing the truncated quadratic rotation literally produces a measurable mismatch. Once we freeze the inferred source, the stationary horizon-amplitude variation fails to match, while a local time-dependent gravitational pulse passes the linearized field-equation tests.

These are numerical solutions with finite-grid checks. Existence of a smooth continuum exterior, the causal characterization of its horizon, and long-time stability are open. No Lean verification is claimed.

**Subsequent spectral test.** With the boundary source frozen, the [global calculation](../qnm/README.md) finds growing rotating modes on these numerical exteriors. The earlier pulse below tests only short-time propagation.

![Numerical rotation and source-preserving perturbation](exterior.png)

## 1. Construction

Use the [two-patch variables and units](../nonlinear/method.md), $\mathrm{Ric}=-4g$, spherical cover and positive rotation. The near-horizon data are the even solutions at $\tau=(G'''/G)'(0)$ and $G'(0)=0$. For each horizon we compute an inner Gaussian-null Taylor solution, with angular degree 48, radial scale 1.2 and order $N$. Match at $z_c=1-s/x=0.5$ with the clock factor fixed to one. The comparison $s$ is determined from the equal-spin Kerr match. The exterior solves all nine nonlinear stationary Einstein–DeTurck equations. At the cut we prescribe the induced geometry and impose the two gauge conditions. At the other end the compactified grid includes conformal infinity.

The [new inverse solve](drive.py) frees five functions in the leading boundary metric. Choose a representative with unit lapse after division of the metric by $x$, and an isotropic base angle with $B=F$. In the [existing field order](../nonlinear/method.md#1-unknowns-and-boundary-conditions) the end data are
$$
 (0,j,0,0,b_*,0,h,t_*-Hv,v),\qquad H=\mu/2+(1-\mu^2)h .
$$
Here $j,b_*,t_*$ expand in $P_\ell$ at even degrees through $L$, while $h,v$ use $P_\ell'$ from degree two. The physical shifts are $V=\Omega_0v$ and $W=\Omega_0(1+t_*-Hv)$. We initialize with the [analytic first variation](../source_shape/README.md), transformed to this representative. The reference metric extends the same end data inward with a cubic ramp, plus a decaying continuation of the wall fields. It varies with the five functions during the inverse solve.

In each Newton step eliminate the bulk by the fixed-source Jacobian. The remaining least-squares step chooses the five boundary profiles to reduce the normal-derivative mismatch. Project the seven orthonormal second fundamental form jumps on scalar, spin-one and spin-two harmonics through $L$. The projection is overdetermined. We also test all seven unprojected components on separate angular nodes. The [radial map](stretch.py) uses $z=\exp(-D v^p)$ with $D=-\log z_c$ and $v$ on a Lobatto grid between zero and one. Powers $p=2,3$ soften the effect of the expected boundary logarithms. No global smoothness of the compactification is assumed.

## 2. Residuals and independent checks

[Results](results.csv) are sampled maxima. The Einstein tests use the [physical circular equations](../nonlinear/gram.md) in an orthonormal frame with the gauge terms removed. The outer check samples off the collocation grid through $1-z=10^{-8}$, the inner check from $\rho=0.002$ to the cut. At the cut we compare induced metrics and second fundamental forms in a common frame. The spin column is maximum relative drift from the horizon value at 16 outer radii through $z=0.94$. All checks are numerical, with no bound between sample points.

| $\tau$ | Outer grid $n\times m$ | $L,p,N$ | Inner Einstein | Outer Einstein | Metric jump | Curvature jump | Spin |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.10 | 32 × 12 | 12,3,44 | 4.1e−10 | 9.5e−10 | 8.1e−13 | 1.9e−11 | 6.5e−12 |
| 0.25 | 32 × 13 | 12,3,44 | 4.1e−10 | 2.5e−9 | 6.2e−12 | 2.9e−10 | 2.5e−13 |
| 0.50 | 34 × 14 | 14,3,44 | 4.1e−10 | 5.4e−8 | 4.4e−12 | 2.4e−10 | 8.1e−12 |

The largest outer Einstein residual on the coarser meshes is $1.1,1.3,2.4$ times $10^{-6}$ respectively. Moving the cut to $0.465$ at $\tau=0.25$ gives a $4.3\times10^{-9}$ jump and changes the degree-four rotation by $2.1\times10^{-7}$. The grid and angular cutoff also change in this test. The leading determinants are positive on the sampled domain where required, and the boundary latitude is monotone. The inverse problem attenuates high angular degrees strongly, so small interface jumps alone are a poor estimate of boundary accuracy.

**Independent radial comparisons.** Starting from the same horizon reconstruction, [outward integration of the tangential equations](../outward/README.md) reaches $\rho=10^6$ without imposing an outer boundary. [Comparison in the same invariant frame](comparison.csv) gives maximum differences across the five source functions of $1.16\times10^{-6}$ at 0.10 and $1.25\times10^{-4}$ at 0.25. At 0.25 the two values of $[q]_4$ differ by $1.5\times10^{-9}$. A [different selection of radial constraints](../global_driven/README.md) extrapolates $[q]_4$ at 0.50 to 0.08552644 versus 0.08552633 here. The methods share horizon data and some tensor code. Outward propagation is sensitive to angular resolution and the far-end spin flux suffers severe floating-point cancellation. These comparisons test the leading boundary metric, without claiming reliable extraction of its subleading stress tensor.

The [tilted $n=0$ branch](../global_driven/README.md) has separate long-interval candidates at $a=G'(0)/\tau=0.04$ and $\tau=(G'''/G)(0)=0.05,0.10$. This is the region of interest on the [small-mode sign diagram](../../spectrum/zero_sign/README.md). Its two-parameter response in degrees three and two appears nonsingular. The larger tilted example lost monotonicity of the boundary label on one higher-degree continuation. These candidates have weaker support than the compactified symmetric solutions.

## 3. Source and literal quadratic boundary test

Set $U=2g_{\psi\phi}/g_{\psi\psi}$. Divide the boundary metric by $g_{\psi\psi}$, normalize time so that the mean lapse in $dU$ is one and remove the mean rigid rotation in the same measure. The source in [fine10](fine10_source.csv), [fine25](fine25_source.csv) and [fine50](fine50_source.csv) is
$$
 -N^2 dT^2+(d\Psi+U\,d\phi/2+q\,dT)^2+
 \frac{E\,dU^2}{4(1-U^2)}+\frac{F(1-U^2)}4(d\phi+VdT)^2 .
$$
The table column dU is $dU/d\mu$. The time and rotation constants in [results.csv](results.csv) give $T=\mathrm{clock}\,t$ and $\Psi=\psi+\mathrm{omega}\,t$ in the outer chart. The same normalization preserves the previous quadratic $q$ through this order since the first-order mean lapse ratio vanishes in the moving Kerr time.

We [re-solved the outer problem](prescribed.py) fixing only the rotation $q$ to the [quadratic formula](../deformed/README.md), retaining the other four nonlinear profiles, clock, rigid rotation and horizon cut. The finite angular interpolation error in $q$ is below $4.5\times10^{-7}$ in all runs.

| $\tau$ | Nonlinear $[q]_4$ | Max change in $q$ | Jump with quadratic $q$ | Jump with inferred source |
|---:|---:|---:|---:|---:|
| 0.10 | 0.01734504 | 0.0000754 | 0.0000650 | 1.9e−11 |
| 0.25 | 0.04326979 | 0.0010673 | 0.0009018 | 2.9e−10 |
| 0.50 | 0.08552633 | 0.0073558 | 0.0061462 | 2.4e−10 |

[These results](prescribed.csv) show that the higher-order correction matters in the tested continuation. The earlier calculation fixed the other source functions only to first order. There was no unique all-orders Dirichlet datum. This direct comparison concerns the specified completion and frame. It does not rule out every other solution with a given boundary geometry.

## 4. Perturbations with the full source frozen

* [Stationary linearized vacuum matching](../fixedsource/README.md) keeps every end field fixed. At $\tau=0.25$ the balanced derivative of the degree-four Hopf curvature mismatch is $+0.09448080$ per amplitude, confirmed by centered nonlinear differences. Minimizing the seven-component RMS over changes of clock and rotation leaves 0.07433574. This is evidence against the smooth family tangent as a fixed-source zero mode. The Kerr positive control restores the predicted boundary source and reduces its degree-four mismatch from 0.0955 to about $2\times10^{-9}$.
* [Dynamical gravitational data](pulse.md) preserve the boundary by compact support. The non-gauge linearized solution at $\tau=0.25$ has a nonzero invariant response at $t=0.016$. On the finest grid the peak coordinate residual in the unreduced linearized Einstein equations is $4.6\times10^{-8}$. This evolution stops before a signal can return from either end. It makes no assertion about the global mode spectrum or stability.

## 5. Reproduce and inspect

Use Python with NumPy, SciPy, mpmath and Matplotlib, from this directory. The saved [outer metrics](fine25.npz) contain $z,\mu$ grids (keys z,u), the nine fields y, the reference initial, source coefficients par, and the parameters needed to regenerate the inner patch using [shoot_wall.py](../nonlinear/shoot_wall.py). The archive clock is the inner matching factor, one. The CSV clock normalizes boundary time. A fresh solve of the 0.25 coarse and refined grids reproduced all stored field values on the test machine.

~~~python
from refine import load_solution
import numpy as np
p,y,par = load_solution("fine25.npz")
G,h = p.outside(y, np.array([.6,.8]), np.array([-.5,0.,.5]))
print(G[0].shape, h[0].shape)  # (6,3,3) and (6,2,2)
~~~

The blocks give the metric on the Killing directions and their orthogonal base. Their remaining two tuple entries give derivatives in $(u,\mu)$ with $u=\log(x-s)$. Evaluate away from $z=1$ and the axes. The scripts below first regenerate the metric files, then test them. With the archives present start at validate_finite.py. Use one BLAS thread to limit overhead.

~~~sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B drive.py .1 24 9 .5 8 40 2 a.npz --cold
python3 -B drive.py .25 26 11 .5 12 40 2 test25.npz
python3 -B drive.py .5 28 12 .5 12 40 2 test50.npz
python3 -B drive.py .25 28 12 .465 10 40 3 cut25.npz
python3 -B refine.py a.npz fine10.npz 32 12 12 3 44
python3 -B refine.py test25.npz fine25.npz 32 13 12 3 44
python3 -B refine.py test50.npz fine50.npz 34 14 14 3 44
python3 -B validate_finite.py
python3 -B prescribed.py
python3 -B ../fixedsource/experiment.py
python3 -B pulse_scan.py
python3 -B plot.py
~~~
