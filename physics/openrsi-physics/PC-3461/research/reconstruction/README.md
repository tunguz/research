# Reconstructing gravitational perturbations on the non-Kerr horizons

**PC-3461 · 14 December 2026 · five-dimensional vacuum gravity with negative cosmological constant**

For each of the [two certified angular modes](../spectrum/README.md), we obtain a smooth solution of the **linearized Einstein equations** from a scalar wave. We exhibit compact, constraint-satisfying initial data with negative gravitational canonical energy and nonzero gauge-invariant radiative curvature. A separate construction gives special compact data for which curvature grows exponentially under a specified reflecting prescription.

**Scope.** The statements concern the Poincaré throat on the spherical cover. The reflecting condition is an added choice for one separated mode at the timelike end. The horizon geometry alone does not determine that choice. The construction supplies neither a full gravitational boundary problem for generic data nor a stability theorem for a black-hole exterior. The analytic work has not been checked in Lean or externally refereed.

## 1. Backgrounds and checks

The solutions have $\operatorname{Ric}=-g$, $c=1$ and order one. We label them by $\tau=(G'''/G)'(0)$. The Fourier pair is real after combining conjugates. Both modes are invariant along the rotation field $K=\partial_{\phi^1}$, even though the second varies around each primitive circle.

| $\tau$ | Sector | Numerical $\lambda$ | Certified upper bound | Largest numerical Einstein residual | Numerical normalized packet energy |
|---:|:---:|---:|---:|---:|---:|
| $-6$ | $(0,0)$ | −0.250467180644 | $<-0.25045$ | $6.89\cdot10^{-12}$ | $-8.3854\cdot10^{-5}$ |
| $+4$ | $\pm(2,-2)$ | −0.250789084149 | $<-0.25078$ | $2.17\cdot10^{-11}$ | $-4.0576\cdot10^{-4}$ |

The interval certificates prove an exact smooth background and the existence of an eigenvalue below the bound in each listed sector. Compact ellipticity supplies smooth eigentensors. We reconstruct from an eigenfunction, **not** the polynomial trial tensor used to prove its eigenvalue bound. The displayed residuals are direct coordinate evaluations of all components of $\delta(\operatorname{Ric}+g)$ at 81 points per packet, including the smoothed edges, at angular degree 36 in locally scaled coordinates. They test numerical approximations. The proofs below use the exact equations and spectral inequalities.

![Axial projection of the radiative curvature of the two packets](curvature.png)

This shows the initial radiative Weyl tensor evaluated twice on $r\partial_r$ at fixed ingoing time and twice on the unit fibre direction $K/|K|$. Each panel uses its own peak magnitude and an arbitrary common phase for that mode. The displayed relative angle is $\theta_- -\theta_+$ for the positive-spin rotations. The second mode changes sign four times as that angle goes around a circle, except on nodal sections. [Figure data](curvature.csv) · [Plot code](plot.py)

## 2. The metric

In the ingoing chart $v=T-1/r$, $\phi^1_{\rm in}=\phi^1-\log r$, set $\eta^i=dx^i+r K^i dv$, where $x^i$ are the three section coordinates. Write $D$ for the section connection and $\gamma$ for its metric. The background is
$$
 g=G(2dv\,dr-r^2dv^2)+\gamma_{ij}\eta^i\eta^j .
$$

Let $U$ be a trace-free angular eigentensor of [Durkee and Reall (2.20)](https://arxiv.org/pdf/1012.4805#page=8) with eigenvalue $\lambda$ and signed vector $+K$. The numerical spectral code uses $-K$, so we pull its tensor back by simultaneous angle inversion. The angular factor of the metric is $Y=G U$. Define
$$
 C_i=K^jY_{ij},\qquad Z_i=C_i+G D^jY_{ij},\qquad
 W_i=C_i-(D^jG)Y_{ij},\qquad
 M=K^i Z_i+D^i(GZ_i)+G D^i W_i.
$$
For the two sectors in the table the radial equation and primitives are
$$
 2f_{vr}+\partial_r(r^2 f_r)-\lambda f=0,\qquad
 F=\frac{2f_v+r^2 f_r}{\lambda},\qquad
 J=\frac{2F_v+r^2f-2rF}{\lambda-2}.
$$
These radial derivatives hold $v$ fixed. The result is
$$
 \boxed{\delta g=fY_{ij}\eta^i\eta^j-2FZ_i\,dv\,\eta^i+JM\,dv^2.}
$$

* [Derivation](hertz.md) solves the radial constraints, reduces the angular Einstein equations, closes the remaining equations by the Bianchi identity and proves regularity and nontriviality. The note also derives the modified radial equation for charged angular sectors.
* [Symbolic checks](hertz_check.py) verify intermediate identities. A flat-space test reveals a problem with a literal use of two printed Hertz-potential formulas, discussed in the derivation. The proof uses the Einstein equations directly.
* [Independent five-dimensional check](einstein.md) compares the full linearized Riemann and Ricci tensors with the construction and tests a pure gauge. Dropping the angle inversion or the factor $G$ causes order-one residuals. [Detailed results](einstein.csv)

In the Gaussian null coordinate $\rho=Gr$ the gauge-invariant radiative Weyl block reduces in this gauge to $-U_{ij} f_{rr}/(2G)$. A wave affine in $r$ at fixed $v$ would have to vanish by the scalar equation at these eigenvalues. Thus the reconstruction cannot be removed by a coordinate transformation.

## 3. Which perturbations are admissible?

Admissibility here means that the linearized constraints hold, the fields are smooth in regular axis and horizon charts, the gravitational symplectic pairing is finite, and any end condition used is stated explicitly. We distinguish the following choices.

| Initial data and end prescription | Conclusion |
|---|---|
| Smooth compact packet, before signals reach the timelike end | Negative canonical energy, vanishing linearized surface charges at the ends and a unique local Cauchy development |
| Same packet, open end | An explicit continuation through every finite future-horizon time is available. Flux can pass through the timelike end. |
| Same **unmodified** packet, fixed real reflecting phase | The high-growth projections obstruct global radial $L^2$ continuation past first contact. |
| **Modified** compact packet, any one fixed reflecting phase | A convergent differential series removes the unbounded tail of growing projections while preserving compact support and negative energy. The remaining evolution has exponential gauge-invariant curvature growth. |
| Finite wall with Dirichlet data on the separated scalar | A well-posed cutoff problem with a growing projection for the original packet. The wall is an extra boundary. |

**Energy.** [The current calculation](energy.md) starts with [Hollands and Ishibashi (4)–(6)](https://arxiv.org/pdf/1408.0801#page=7) and proves that the section integral of the gravitational symplectic current equals a positive multiple of the neutral scalar current. With $z=1/r$ the initial packet is $f(0,z)=\sqrt z\,w(\log z)$, $f_T(0,z)=0$. Here $w$ is the first cosine on $[-80,80]$ convolved with a smooth unit mollifier of radius 1. The support $e^{-81}\le z\le e^{81}$ is broad but compact. The energy divided by the positive angular normalization and $\|w\|_2^2$ is $\lambda+1/4+\|w'\|_2^2/\|w\|_2^2$. The derivative quotient is below $0.000402$, proving both signs even with the small modification described below. [Direct current comparison](current_check.py)

**Growth with a specified boundary.** [The reflecting construction](reflecting.md) fixes the real phase of the oscillatory $\sqrt z$ falloff at $z=0$. It uses the [inverse-square operator spectrum](https://arxiv.org/pdf/1604.03340#page=29) to eliminate exactly the arbitrarily fast part of the negative spectrum. These data have zero integrated symplectic flux at the end and evolve for every finite Poincaré time. The modification can be arbitrarily small in every fixed finite derivative norm. It changes the outcome because unrestricted evolution at that phase is unbounded even in finite graph norms. The claim is analytic. Rounding the data or truncating the differential series does not enforce those infinitely many cancellations. [Filter checks](reflecting.py)

**Other continuations.** [The radial analysis](radial.md) derives the open Green kernel, the obstruction for the original nonnegative packet, the smooth horizon extension and the finite-wall comparison. These are distinct experiments with different boundary assumptions.

## 4. Using the computed fields

Run in this directory. Each function returns real tensors. The examples use an interior orbit coordinate $x$ and the ingoing angle $\phi^2$. At the axes the coordinate frames degenerate, and the derivations use regular polar charts there.

~~~python
from data import initial
from radial_horizon import metric
from growing import fields

h, dt_h, weyl = initial(tau=-6, x=0.35, y=0.0)   # T=0, y=log r
h_future = metric(tau=4, x=0.35, v=1.0)          # open continuation at r=0
h_mode, weyl_mode = fields(tau=4, x=0.35, r=1.0, v=0.0, kappa=1.0)
~~~

* [Initial data](initial.csv) use the coframe $(r\,dv,dr/r,e^i{}_j\eta^j)$ on the static patch. The output includes the Killing derivative and the radiative block with radial leg $r\partial_r$ at fixed $v$. The spatial frame order is orbit direction, horizontal circle, fibre. [Generator](data.py)
* [Future horizon samples](radial_horizon.csv) use the smooth ingoing coframe $(dv,dr,e^i{}_j\eta^j)$ at $r=0$ for the **open** continuation of the original packet. The table covers 39 advanced times on each geometry. [Generator](radial_horizon.py)
* [Separated solution samples](growing.csv) use the same unscaled ingoing coframe and the radial leg $\partial_r$. This is a separate, noncompact exact radial solution $e^{\kappa T}\sqrt z K_{i\beta}(\kappa z)$, $\beta=\sqrt{-\lambda-1/4}$. Choosing $\kappa=1$ fixes a reflecting phase for illustration. It is not a prediction of the physical growth rate. This pure exponential has zero canonical self-energy by antisymmetry. The negative-energy examples above are wave packets. [Generator](growing.py)

All sample tables use numerical eigentensors. Their overall perturbation amplitudes are arbitrary. Coordinate magnitudes across many decades of radius or time should not be compared as an instability diagnostic.

## 5. Reproduction

Use Python with NumPy, SciPy, SymPy, mpmath and python-flint. The figure also requires Matplotlib. The inputs are saved locally in the [spectrum package](../spectrum/README.md). Leave assertions enabled.

~~~sh
python3 -B verify.py
python3 -B plot.py
~~~

The [replay](verify.py) includes both previous background and BF certificates, the symbolic reconstruction identities, the energy bounds, the coordinate residuals, and the radial and horizon tests. It regenerates the numerical tables. These checks support the written arguments. They are not a formal proof checker for those arguments.
