# Outward nonlinear continuation with a free conformal end

The strongest numerical candidate here has $\tau=0.1$ on the reflection-symmetric $n=1$ branch, where $\tau=(G'''/G)'(0)$. A second candidate at $\tau=0.25$ shows poorer angular convergence. We integrated the nonlinear discretized equations from the degenerate horizon out to $\rho=10^6$, measuring the required source without prescribing perturbative coefficients. The [elliptic calculation](../finite/) uses a different exterior method with the same underlying horizon model.

The outward calculation stops at a large finite radius. It does **not** prove extension to infinity, convergence of the horizon series, or existence of an exact Einstein metric. All numerical errors below are diagnostics without interval enclosures.

## Files and conventions

The main candidates are [the first metric](solution_0.1_28.npz) with [its end](boundary_0.1_28.csv) and [the second metric](solution_0.25_16.npz) with [its end](boundary_0.25_16.csv). The [degree-20 metric](solution_0.1_20.npz) gives a resolution check for the first. Load with [archive.py](archive.py) from this directory.

~~~python
from archive import Archive
m = Archive("solution_0.1_28.npz", nq=54)
g, dg, ddg = m.metric(3.0)
~~~

These are the metric, first and second partial derivatives on the angular Gauss nodes $\mu$ stored in the attribute $m.x$, in [wall conventions](../nonlinear/shoot_wall.py), ordered $(v,\rho,\mu,\psi,\phi)$, with derivative directions $(\rho,\mu)$. Here $\mathrm{Ric}=-4g$. The chart is ingoing, corotating and uses unit trace of the first transverse derivative. Evaluate at $0<\rho\le10^6$. The scaled variables have regular limits at the horizon.

[extract.py](extract.py) takes the induced four-metric and removes meridional cross terms by the Schur complement of the three Killing fields. The last-cut CSV files use the original volume label $\mu$, invariant latitude $U=2g_{\psi\phi}/g_{\psi\psi}$ and its derivative. The column $b$ is the raw $g_{\psi\psi}/(\rho+1.6)^2$. Divide by the actual $g_{\psi\psi}$ to fix the conformal representative. The remaining columns give
$$
 -N^2 dT^2+(d\psi+\tfrac U2(d\phi+VdT)+W dT)^2
 +\tfrac14\big[E\,dU^2/(1-U^2)+F(1-U^2)(d\phi+VdT)^2\big].
$$
We normalize the mean of $N$ in $U$ to one and the mean of $q=W+UV/2$ to zero. Equivalently $\partial_T=(\partial_v-\bar q\partial_\psi)/\bar N$ using the two raw means in [moments.csv](moments.csv). The degree-four coefficients are $0.01734503650$ and $0.04326978913$. The [quadratic expansion](../deformed/) uses a different clock. The degree-two, six and eight coefficients are insensitive to first-order clock changes through quadratic order.

## Continuation and residuals

[outward.py](outward.py) uses the same compactified metric variables as [the inner series](../nonlinear/shoot.md). The primary runs use Taylor order 60 in $z=\rho/(1.6+\rho)$ through $\rho=2$. Thereafter we evolve in $s=\log\rho$. For the ten tangential metric coefficients $X$ with powers of $\rho$ and $(1-z)$ removed, the coefficient of $\partial_s^2 X$ in the weighted tangential Ricci rows is $-g^{11}/2$ times identity, using the inverse metric in the local rescaled frame. Thus the nonlinear right hand side follows by evaluating those rows with this second derivative zero and multiplying by $2/g^{11}$. The other five rows remain independent tests. We project onto the regular associated Legendre basis and use DOP853 for the resulting ODE.

[contour.py](contour.py) reduces high-frequency roundoff by evaluating angular fields on $\mu=\cos(\theta-i\eta)$. For spin $k$, divide by $(1-\mu^2)^{k/2}$ before Chebyshev analysis. The degree-$j$ cosine coefficient for $j>0$ is twice the positive Fourier coefficient on this contour times $e^{-j\eta}$, provided the enclosed strip is analytic. Parity and conjugation reduce the quadrature to one quadrant. Convert back to the real Galerkin moments by Gauss integration of each polynomial against $(1-\mu^2)^k P_j^{(k)}$. The code balances the unknowns by angular degree and decreases $\eta$ in stages from $0.85$ to $0.1105$. No analyticity width is certified. Real-axis checks and sensitivity to truncation are essential.

The archive stores the inner series and 12 log-radius Chebyshev panels. We fit the acceleration on 21 nodes per panel, correct its zeroth and first moments by $(1-x^2)(c+dx)$ in local panel coordinate $x$, and integrate twice. This matches values and the first two log-radial derivatives across the joins. Sampled seam discrepancies are below $10^{-14}$. [outward_checks.py](outward_checks.py) differentiates these panels independently of the evolved equations on 54 **real** angular nodes and 180 radial tests including the joins. It checks all five-dimensional field equations, positive spatial blocks, signature, the [independent circular equations](../nonlinear/gram.md), the Frobenius defect and angular flux. See [radial.csv](radial.csv).

| $\tau$ | angular cutoff | maximum weighted component | orthonormal circular residual | circularity defect | relative spin drift to $\rho=128$ |
|---:|---:|---:|---:|---:|---:|
| 0.1 | 20 | $1.49\,10^{-10}$ | $5.99\,10^{-10}$ | $6.04\,10^{-11}$ | $3.67\,10^{-10}$ |
| 0.1 | 28 | $1.25\,10^{-11}$ | $4.90\,10^{-10}$ | $3.36\,10^{-11}$ | $5.41\,10^{-10}$ |
| 0.25 | 16 | $2.17\,10^{-7}$ | $8.79\,10^{-7}$ | $9.20\,10^{-8}$ | $2.47\,10^{-10}$ |

The raw Komar test deteriorates severely at large radius. Terms in the integral can grow with the cutoff and the charge requires cancellations sensitive to roundoff and fit errors. At $10^6$ the relative defects exceed $10^3$. We make no far-end charge claim. The leading conformal metric is much better conditioned. From $10^5$ to $10^6$ the maximum estimated change across $N,q,V,E,F$ is below $3\,10^{-9}$ for $\tau=0.1$ and $2.4\,10^{-7}$ for $\tau=0.25$. Comparing angular degrees 20 and 28 at $\tau=0.1$ gives about $3.1\,10^{-7}$ over the same five functions. Comparing degrees 16 and 20 at $\tau=0.25$ gives about $1.8\,10^{-4}$. The extra runs also change the contour, Taylor order, scale and starting radius. These changes concern interpolated functions sampled on 199 common latitudes. Higher angular cutoffs can amplify errors, especially at larger amplitude.

## A stationary boundary test

The [centered differences](tangent.csv) vary the horizon amplitude and recompute the entire nonlinear continuation, including the clock, rigid rotation and latitude identification. They give $d[q]_4/d\tau$ about $0.17354$ and $0.17175$ at $0.1$ and $0.25$ respectively. A stationary perturbation generated just by changing $\tau$ would therefore change the imposed boundary metric. This numerical test excludes that particular tangent as a candidate for fixed conformal data. It does not treat arbitrary linearized gravitational perturbations.

## Reproduction

Use Python with NumPy, SciPy and mpmath and leave assertions enabled. The first command regenerates the archives and last-cut tables. The second checks the archived candidates and adds resolution tests. Without the flag it performs the fast checks alone. The last reruns the stationary tangent test.

~~~sh
python3 -B archive.py
python3 -B outward_checks.py --refine
python3 -B tangent.py
~~~
