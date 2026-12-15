# Finite-amplitude exteriors from the radial constraints

**14 December 2026.** Numerical solutions of the stationary biaxial vacuum equations on a long finite radial interval give evidence for deformed-boundary exteriors. The computation measures the boundary metric after integration. We compare it with the [analytic response](../driven/README.md) and test for infinitesimal changes preserving it. Truncation and roundoff errors limit the result. Existence at infinity and dynamical stability remain open.

## Candidates and checks

For $n=0$ take $\tau=(G'''/G)(0)$, $a=G'(0)/\tau=0.04$. This ray enters the region with a positive small eigenvalue on the [sign map](../../spectrum/zero_sign/README.md). For $n=1$ use $\tau=(G'''/G)'(0)$ and $G'(0)=0$. The horizon conventions follow the [inner calculation](../nonlinear/shoot.md). The physical metric uses AdS radius one.

| Branch | $\tau$ | Primary rotation at $\rho=4096$ | Extrapolated | Gram residual | Circularity error | Spin error |
|---|---:|---:|---:|---:|---:|---:|
| 0 | .05 | $Q_3=.03744583$ | .03744696 | $3.58\,10^{-8}$ | $4.86\,10^{-9}$ | $3.43\,10^{-9}$ |
| 0 | .10 | $Q_3=.07173825$ | .07174017 | $1.08\,10^{-6}$ | $1.91\,10^{-7}$ | $9.03\,10^{-10}$ |
| 1 | .25 | $Q_4=.04326862$ | .04326983 | $9.59\,10^{-10}$ | $2.08\,10^{-10}$ | $8.29\,10^{-10}$ |
| 1 | .50 | $Q_4=.08552407$ | .08552644 | $1.45\,10^{-7}$ | $7.34\,10^{-9}$ | $3.93\,10^{-10}$ |

Errors are maxima at sampled radii through $\rho=256$ on 54 independent Legendre nodes in [refined.csv](refined.csv). We use the [physical Einstein equations and Komar integrals](../nonlinear/gram.md) and curl of the circular shift. Spin error divides the largest component drift by horizon $J_\psi$, using $J_\psi=J_L+J_R$ and $J_\phi=(J_L-J_R)/2$. The estimate $(Q(1024)-6Q(2048)+8Q(4096))/3$ eliminates first and second inverse-radius powers. No analytic boundary condition is enforced at the last radius.

The normalized lapse, two base factors and latitude derivative are positive at all reported samples of these four runs. On the tilted examples $dU/d\mu$ reaches minima near $0.668$ and $0.312$ on the last cut. The near-boundary spin computation involves cancellation of large terms. The maximum normalized drift increases to $5.1\,10^{-5}$ by $\rho=4096$. It is much worse with fixed angular degree or when differentiating an interpolant. We use large-radius data for the leading source only.

### Saved fields

[tilted_0.05.npz](tilted_0.05.npz) and [tilted_0.1.npz](tilted_0.1.npz) store the $n=0$ metrics. From this directory one can evaluate them directly.

~~~python
from tilt_archive import Archive
import numpy as np
ex = Archive("tilted_0.05.npz")
g, dg, ddg = ex.metric(8., np.array([-.7, 0., .7]))
source = ex.source(4096.)
Q3 = ex.moments(4096.)["q"][3]
~~~

Angular samples come first, then derivative indices $(\rho,\mu)$, then metric indices $(v,\rho,\mu,\psi,\phi)$. Use $0<\rho\le4096$ and $|\mu|<1$. For $n=1$ use the following.

~~~python
from refined import extend, Exterior
ex = extend(Exterior(.25))
~~~

The archive stores the Taylor metric for $\rho<1$ and only the metric amplitudes on 12 subsequent panels in $\log_2\rho$ as degree-15 Chebyshev polynomials. [tilt_archive.py](tilt_archive.py) differentiates the saved field directly, without radial evolution calls. The [off-node check](tilt_archive.csv) on 85 radii and 58 angular nodes found peak physical residuals through $\rho=256$ below $3.56\,10^{-8}$ and $1.54\,10^{-6}$. Across the changes of angular cutoff at radii 1 and 16, normalized metric and first-derivative jumps were below $10^{-10}$ and $7\,10^{-10}$ respectively. Second derivative changes reached $8.1\,10^{-7}$. In the archived fields the normalized spin error through 256 was below $1.5\,10^{-7}$, but at 4096 it reached 7.6% and 2.0%. Do not infer a conserved boundary charge from these last interpolated cuts.

## What holding the source fixed permits

Set $b=g_{\psi\psi}$, $U=2g_{\psi\phi}/b$, $q=g_{v\psi}/b$ and $V$ equal to the second angular shift. Divide the lapse relative to $\sqrt b$ by its mean with measure $dU/2$ and divide both shifts by that same time factor. Choose the two rigid rotations to remove $P_0,P_1$ from $q$. Removing a term $c U$ from $q$ also removes $2c$ from $V$. There is no third independently adjustable rotation. The remaining spatial factors use orthogonal projection away from the Killing block, as in the [boundary geometry](../source_shape/README.md). Write $Q_j$ for the Legendre coefficients of normalized $q(U)$.

**The nearby stationary amplitudes change the external source.** A compensating tilt on branch zero also appears insufficient. The [two-parameter test](tilt_response.csv) gives the following centered differences at $a=.04$ on the cut at 4096 with step .001 and degree 12 without the final angular increase.

| $\tau$ | $\partial_\tau Q_3$ | $\partial_a Q_3$ | $\partial_\tau Q_2$ | $\partial_a Q_2$ | $\det \partial(Q_3,Q_2)/\partial(\tau,a)$ |
|---:|---:|---:|---:|---:|---:|
| .05 | .72973 | −.000103 | .04056 | −.00637 | −.004646 |
| .10 | .62583 | −.000964 | .11706 | −.02457 | −.01527 |

Step .002 or angular degree 10 at that step retain the signs. At .10 the determinants at 4096 range from −.01527 to −.01523. Near zero, the analytic response predicts the leading determinant $-(0.75824358)(2.58061311)\tau^2$. For $n=1$ the [single-parameter test](susceptibility.csv) gives $\partial_\tau Q_4$ about $.17354,.17175,.16610$ at $\tau=.1,.25,.5$ respectively. These tests concern horizon-parameter variations only. Independent stationary kernels and time-dependent perturbations require separate analysis.

[Small amplitude checks](source_limit.csv) approach the linear and quadratic predictions. At .005 on branch zero the measured $Q_3/\tau$ is .758153 versus .758244 at zero. The measured $Q_2,Q_4,Q_6$ divided by $\tau^2$ are .35030, −1.07059 and −1.10763 versus .35003, −1.07102 and −1.10776. On branch one $Q_4/\tau$ is .173114 versus .173080. A first-order time rescaling can affect the quadratic primary coefficient, so the quadratic comparison uses secondary harmonics.

## Integration and limitations

[collocate.py](collocate.py) uses a method of lines. With $z=\rho/(1.25+\rho)$ use the [radial series](../nonlinear/shoot.py) through order 36 at $\rho=1$, with inner angular degree 20 for $n=0$ and 32 for $n=1$. Continue in $\log\rho$ by DOP853 using the radial Einstein rows and trace-free angular rows. This differs from the [tangential evolution](../outward/) and shares the horizon recurrence. With metric powers as in that recurrence, let $P$ be the net radial power plus $z$ times the count $w$ of angular indices. One normalized radial derivative acts by $\partial_{\log\rho}+P$ and two act by
$$
  \partial_{\log\rho}^2+(2P-1)\partial_{\log\rho}
  +P(P-1)+w z(1-z).
$$

Set all second log derivatives to zero initially and call the residual $R$. With $I=g^{-1}$ in this frame and angular indices $A,B$, the missing accelerations satisfy
$$
 a_{AB}=2R_{AB}/I^{\rho\rho}+\lambda\delta_{AB},\quad
 I^{AB}a_{AB}=2R_{\rho\rho},\qquad
 a_{v i}=-2 R_{\rho i}-I^{\rho A}a_{Ai},\quad i=B,v
$$
in that order. Project these onto regular associated Legendre tensors. On branch zero [tilt_exterior.py](tilt_exterior.py) includes both parities and both primitive angular periods. With $v_\pm$ the two collapsing vectors in the [section reconstruction](../../../GEOMETRY.md), use $m_\psi=v_- -v_+$ and $m_\phi=(v_-+v_+)/2$. For branch one [metric.py](metric.py) uses the reflection-even basis. The angular cutoff is 13 or 16 respectively during the first stage. At $\rho=16$ pad the amplitudes and first derivatives by zeros to degree 28 and continue. This reduces truncation of the nonlinear products after the strongest outward growth.

Stationary outward evolution is sensitive to high angular frequencies. [Fixed-degree results](audit.csv) show the effect. On branch zero, changing initial degree from 10 to 12 to 13 gives $Q_3$ on the last cut in [.03744583,.03744584] at .05 and [.0717379,.0717403] at .10. At degree 15 and .10 the run has a large residual and loses monotone $U$ by $\rho=384$. Reproduce that failure by calling list(check(extend(Tilted(.1,n=15)))) with the imports of [refined.py](refined.py). This rules out a claim of unrestricted convergence with angular degree. The procedure does not settle higher-order radial resonances, the exact infinite-radius limit or existence for a prescribed finite boundary source.

Run these checks with NumPy, SciPy and mpmath using a single BLAS thread and assertions enabled. The tilted solver temporarily substitutes its harmonic basis during setup. Run each script in its own process.

~~~sh
python3 -B audit.py
python3 -B refined.py
python3 -B tilt_archive.py
python3 -B source_limit.py
python3 -B susceptibility.py
python3 -B tilt_response.py
~~~
