# A deformed conformal boundary for the first non-Kerr horizons

**14 December 2026.** The perturbative test succeeds when the whole boundary metric can respond. Even allowing two angular velocities, a round spatial section with constant lapse already fails at first order. We compute the required rotation to second order on the first two branches and construct the exterior as a formal series in horizon amplitude at three seeds. Convergence at nonzero amplitude remains open.

**Follow-up.** The [finite-amplitude solver](../finite/README.md) now measures the nonlinear completion of this source and tests perturbations at fixed boundary geometry.

## The boundary problem

In AdS units $\mathrm{Ric}=-4g$, seek a stationary vacuum metric with both rotations, smooth axes on the spherical cover, a smooth degenerate future horizon in the bifurcating family, and an asymptotically locally AdS end. Allow a stationary biaxial conformal source and powers of the defining function with logarithms. Hold the primitive circles fixed. Solve outward from the prescribed horizon and measure the required source. This is a restricted family of boundary data. It gives a test for a proposed Dirichlet boundary condition.

The analogy with [Horowitz, Kolanowski and Santos](https://arxiv.org/pdf/2211.01385#page=25) is the use of an inhomogeneous external source. Their static charged calculation varies the chemical potential. Here the source is a Lorentzian metric in a rotating vacuum problem.

* [Formal existence](formal.md) at $n=0,1,4$ gives the Einstein equations to every power of the amplitude. Each coefficient extends from the horizon to infinity. This goes beyond a radial Taylor series at one end.
* [The full first-order boundary metric](../source_shape/README.md) includes changes of lapse, spatial shape and both shifts. It forces a logarithmic term and a nonzero quadratic squared-log term. For example the lapse divided by the Hopf length at $n=0$ changes by $(1127/1200)\tau P_3$.
* [The symmetric $n=1$ calculation](../deformed/README.md) gives the rotation in degrees $2,4,6,8$ at quadratic order, with interval bounds.
* Below we give the $n=0$ result on **all fixed tilt rays**, including the ones with opposite small-mode signs. The dependence on tilt in this answer is exact.

## The first branch

Use the normalized $G$ in the $\Lambda=-1$ convention, $\tau=(G'''/G)(0)$ and $G'(0)=a\tau$. Put $b=g_{\psi\psi}$, $U=2g_{\psi\phi}/b$ and $q=g_{T\psi}/b$ on the boundary, with $T$ physical time. Use the labelled Hopf angles with seed fibre form $d\psi+\mu\,d\phi/2$. A rigid choice of frame adds an affine function of $U$ to $q$. Remove these two harmonics. To fix time scale one may divide $q$ by the value of the lapse ratio $N/\sqrt b$ at $U=0$. That normalization contributes no linear factor here by reflection. Write $P_j=P_j(U)$.

The required response through second order is
$$
\begin{aligned}
 q(U)={}&\frac{14}{25}\sqrt{\frac{11}{6}}\,\tau P_3\\
 &+\tau^2\big[(0.453249986370190-2.580613108381711\,a)P_2\\
 &\qquad+(-1.009540941169692-1.536879325870955\,a)P_4\\
 &\qquad-1.107756252591472\,P_6\big]+O(\tau^3).
\end{aligned}
$$
Each displayed decimal coefficient is rounded to within $6\times10^{-16}$. The remainder is formal. Degree six cannot be removed by tuning the tilt. For example at $a=0.04$ the three quadratic coefficients are approximately $0.35002546,-1.07101611,-1.10775625$.

## What this implies for the sign comparison

The [local spin and spectral analysis](../../spectrum/zero_sign/README.md) finds a region where the small biaxial eigenvalue is positive on one non-Kerr horizon and negative on both its Kerr match and its second non-Kerr partner. The positive member has the smallest area. **Matching the spins does not match the external source.**

In fact let $z$ denote the slope of the matched Kerr warp and $u=G'(0)$. The formal construction applies in two parameters $(\tau,u)$ by grouping coefficients of the same total degree. Let $Q_3$ be the normalized boundary coefficient of $P_3$ above. Then
$$
 z=u+3\tau/140+O_3,\qquad
 Q_3=\tau\left(\frac{14}{25}\sqrt{\frac{11}{6}}+O_2\right).
$$
Here $O_d$ denotes total degree at least $d$. The second formula uses reflection and $Q_3=0$ on the Kerr intersection $\tau=0$. Thus $(z,Q_3)$ are **formally invertible** coordinates for this branch. One can specify this one drive amplitude and one spin coordinate and solve for every remaining source coefficient order by order. At fixed $z$ the difference of the two $Q_3$ series at $\tau$ and $\nu$ factors as $\tau-\nu$ times a unit with positive constant term. This separates distinct formal partners even when they have high-order contact at the fold. The inverse function theorem would give actual local separation for a jointly smooth family realizing this response.

Consequently the three throats do not give three competing perturbative solutions with identical boundary data. The mode comparison alone cannot identify a dynamical endpoint. An exact family would require control in amplitude. A stability test would additionally require perturbations with the external source held fixed.

## Calculation and checks

The [derivation of the mixed response](mixed.md) gives the source, changes of gauge and normalization. The calculation uses the [linear Kerr tilt](linear_tilt.md) and the [quadratic radial equations and interval method](../deformed/README.md). For reproduction with Python, SymPy and python-flint, run from this directory with assertions enabled.

~~~sh
python3 -B ../local_seeds.py
python3 -B ../source_shape/source_check.py
python3 -B ../source_shape/fg_check.py
python3 -B linear_check.py
python3 -B second.py
python3 -B tilt.py
python3 -B ../deformed/source.py
~~~

[second.py](second.py) checks the pure degree-three forcing in additive and exponential matrix variables, the independent horizon normalization, two further Einstein rows through fifth radial order and interval bounds on all three transfers. [tilt.py](tilt.py) solves the mixed problem exactly, calls the [remaining Ricci checks](tilt_constraints.py) and compares exact poles to independent Arb transfers. The [linear check](linear_check.py) starts directly from the unequal-spin metric. These arguments and certificates are outside Lean.
