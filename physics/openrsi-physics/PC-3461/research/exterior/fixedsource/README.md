# Fixed-source stationary gravitational response

**Result.** On the computed [finite-amplitude exteriors](../finite/README.md), the symmetric horizon-amplitude variation fails a stationary vacuum matching test when the conformal boundary metric is held fixed. The discrepancy appears in the normal derivative of the Hopf-circle length. The entire leading metric is frozen, including the lapse, both shifts, spatial geometry and latitude label. The angular velocity and the relative normalization of the horizon generator can adjust.

The test concerns smooth stationary, biaxial, reflection-symmetric changes of $\tau=(G'''/G)'(0)$ on the $n=1$ branch. It uses the numerically continued Gaussian-null collar. **This does not establish absence of every zero mode or dynamical stability.** Neither calculation has a rigorous continuum error bound.

## Measurements

Derivatives are per unit $\tau$. The surface lies at $z_c=0.5$ in the [exterior conventions](../nonlinear/method.md). The degree-four number is the signed Legendre coefficient of the change in $K_{\widehat\psi\widehat\psi}^{\rm out}-K_{\widehat\psi\widehat\psi}^{\rm in}$ after balancing the frame. The minimum RMS measures the discrepancy in all curvature components minimized over **all** clock and rigid rotation variations. A smooth match would give zero in both columns. The last column is the sampled maximum component of the linearized physical Einstein residual on the outer patch, in the background orthonormal frame.

| $\tau$ | Grid $n\times m$ | Degree four | Minimum RMS | Linearized residual |
|---:|---:|---:|---:|---:|
| 0.10 | 24 × 9 | +0.09509057 | 0.07477280 | $1.9\,10^{-7}$ |
| 0.10 | 32 × 12 | +0.09509057 | 0.07477280 | $2.9\,10^{-7}$ |
| 0.25 | 26 × 11 | +0.09448080 | 0.07433574 | $1.4\,10^{-6}$ |
| 0.25 | 32 × 13 | +0.09448080 | 0.07433574 | $2.1\,10^{-6}$ |
| 0.50 | 28 × 12 | +0.09349335 | 0.07368035 | $1.6\,10^{-6}$ |
| 0.50 | 34 × 14 | +0.09349335 | 0.07368035 | $2.6\,10^{-6}$ |

The projections are stable across the two grid choices. The maximum physical residual increases somewhat on refinement. The input derivatives use finite differences of high-order collar coefficients and the linear systems are ill-conditioned. Digits in [the CSV](response.csv) are for reproduction, without certification. The background matching discrepancy and its derivative are separate quantities. A small discrepancy at the background does not require its derivative along a change of horizon amplitude at fixed source to be small.

A separate sensitivity test changes the joining surface to $z_c=0.465$ at $\tau=0.25$. The signed degree-four discrepancy becomes $+0.08643501$, the least RMS $0.06778080$ and the sampled linearized residual $2.7\,10^{-7}$ or less. The size of the mismatch depends on the cut. Its sign and failure to vanish persist in this test.

## Linearized equations and interface

Keep the mesh, reference metric, time coordinate, primitive angle frame and all nine outer Dirichlet fields unchanged. At the inner cut prescribe the seven induced data from the Gaussian-null solution and zero variation of both Einstein–DeTurck vector components. The unknowns are the two remaining wall fields and all nine fields at each interior node. For each inner direction $i$ the collocation equations give
$$
 \mathcal J D_i^{\rm unknown}=-(\partial_{\rm wall}\mathcal E)b_i .
$$
Here $\mathcal E$ includes the two gauge rows at the cut and $b_i$ is the variation of the prescribed fields. [wall_response.py](wall_response.py) computes the local derivatives by complex step and uses the scalar principal part for the highest derivatives. One factorization solves three systems.

1. Vary $\tau$ with $s$ and the matching labels fixed. Differentiate the collar, its curvature and horizon Komar charge by fourth-order Richardson extrapolation from centered steps $0.002,0.001$. Keep the same radial order as the supplied background. Since $\tau$ uses the normalized volume coordinate and the intrinsic warp, changing it cannot be a pure coordinate perturbation.
2. Vary the logarithm of the relative time scale. This multiplies both interior shifts and the lapse by the same factor.
3. Vary the interior rigid Hopf angular velocity. This adds a constant to $W$ in the exterior chart. Reflection excludes a separate rigid $\phi$ velocity.

The last two variations leave the intrinsic Komar charge and the orthonormal curvature entries of the inner cut unchanged. They allow a change of generator relative to the fixed asymptotic time. The angular momenta are allowed to change with the horizon.

Take the normal toward infinity on both sides. For a constant radial cut, $K_{\widehat\psi\widehat\psi}=\tfrac12 n(\log b)$ with $b=g_{\psi\psi}$. Differentiate curvature components in the adapted frame on each side, including the variation of that frame. Form a three-by-three matrix of outputs from the three directions. Its rows are the outer minus inner change in total Hopf Komar charge, the mean difference in $\delta K_{\widehat t\widehat t}$ and the degree-four difference above. Use the fixed inner volume label $\mu$ with $2m+8$ Gauss–Legendre points and project using $9P_4/2$. A smooth solution requires every row to vanish.

Set the first input to one and choose the frame inputs to set the first two rows to zero. The two-by-two condition number is about 12. The remaining third row gives the first diagnostic. Separately minimize the RMS of all seven jumps by least squares over the two frame inputs. The RMS uses the sum of squares of the six symmetric Killing-block entries with off-diagonal multiplicity two plus the squared meridional curvature difference, averaged in $d\mu/2$. This positive frame norm measures matching and depends on the chosen orthonormal frame.

Evaluate the derivative of [the physical Gram equations](../nonlinear/gram.md), gauge vector and Komar integral independently. The physical check uses radial Chebyshev roots in the adapted mesh variable crossed with 21 angular points through $|\mu|=0.995$. Angular momentum is checked on eight cuts. The variation of the DeTurck vector stays below $8\,10^{-8}$ and drift in the charge derivative below $5\,10^{-10}$ in the table. The interface discrepancy prevents interpreting the pair of perturbations as a smooth global mode.

## Controls

* **Allowed Kerr direction.** Vary the size of exact extremal Kerr at $s=7/5$ with fixed $x-s$ and fixed frame at infinity. Include the change of rigid rotation in the inner shift to keep that frame fixed. The frozen-source outer solve agrees with the analytic extrinsic curvature derivative to better than $10^{-9}$ on the $32\times10$ grid.
* **Amplitude direction at Kerr.** Changing $\tau$ with the source fixed gives a degree-four discrepancy of $0.09550462$ on the $32\times10$ grid. As a separate control, permit exactly the predicted [linear boundary deformation](../source_shape/README.md), in the unit-lapse representative. Vary the reference consistently for this control only. The degree-four discrepancy falls to $2.1\,10^{-9}$ and the maximum of all component discrepancies is below $8\,10^{-8}$.
* **Direct nonlinear difference.** At $\tau=0.25$ on the $26\times11$ grid, solve the nonlinear outer equations again with the perturbed collar at both signs of each step. Apply the time and rotation variations above. Keep the outer nodal fields bitwise unchanged. Centered differences for the degree-four discrepancy give $0.09448080012$ and $0.09448080001$. The maximum absolute differences from the linearized fields in all nine variables are $4.48\,10^{-7}$ and $1.12\,10^{-7}$.

## Scope and reproduction

The test assumes the smooth continued collar branch and the specified symmetries. It uses one coordinate identification of the cut and a numerical inverse for the fixed-source outer equations. It cannot exclude independent transverse data at a resonance, loss of gauge regularity, additional solutions of the continuum boundary problem, less symmetric perturbations, or time-dependent modes.

Run from this folder with NumPy, SciPy and mpmath, with the seven background files present in the adjacent finite directory.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B experiment.py
~~~

[experiment.py](experiment.py) regenerates [response.csv](response.csv) and the outer response files [at 0.10](fine10_variation.npz), [at 0.25](fine25_variation.npz) and [at 0.50](fine50_variation.npz). In each file, **dy** is the balanced outer first variation in the background variables, **params** holds the three input coefficients, and **moments** holds the three-by-three output matrix. The last radial row of **dy** is exactly zero. In the CSV **cond1** estimates the one-norm condition number of the unscaled collocation Jacobian, **lin** gives the maximum derivative residual on the collocation rows over all input columns, **fd** gives the estimated leading truncation correction to the smaller centered difference, and **minimum** gives the least RMS. Rows marked **cd** give the separate nonlinear differences.
