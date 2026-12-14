# Can the two non-Kerr horizons be joined to a round AdS exterior?

**14 December 2026 · Nonlinear calculation for independent review**

**Neither numerical construction joined smoothly.** For both order-one horizons, the inner and outer metrics agreed closely at a timelike cut. The derivative of the Hopf-circle length normal to that cut disagreed. A smooth vacuum black hole requires both to agree. This rejects the computed pairs as smooth completions. Whether a different exterior exists for either horizon remains open.

We imposed stationarity, biaxial symmetry, orthogonal transitivity, the spherical cover, reflection exchanging the two spins, and a round Einstein-static conformal boundary. The nonlinear computations use floating-point approximations to the [two certified profiles](../../spectrum/audit.md). They are outside Lean. A [separate interval calculation](axes_transfer.md) concerns the linearized Kerr problem.

**Follow-up.** The [additional branch search](branches/README.md) found three outer roots at the same cut for each example, including a pair meeting at a fold. All six retain a scalar mean-curvature mismatch. At two more cuts the equatorial circle derivatives agree numerically while other components disagree. The follow-up includes a [conditional obstruction for restricted rotation](branches/obstruction.md) and a [near-Kerr estimate](branches/quadratic.md).

The [degree-four scalar tests](branches/degree4/README.md) allow both rotations. They give conditional exclusions on finite-amplitude wall data and on a short normal slab. The near-Kerr sign calculation covers all seed cut depths $D\ge3$.

## What was solved

1. **From the horizon outward.** The [Gaussian null solver](shoot.md) computes the nonlinear radial Taylor recurrence for the actual $\tau=-6$ and $+4$ horizons. It gives the metric and first derivatives on each joining cut. An independent higher-order calculation tests how far the inner solution can be followed. It loses accuracy before reaching infinity.
2. **From the outer boundary to the cut.** The [exterior solver](method.md) solves nine coupled stationary Einstein–DeTurck equations with round leading data at infinity and the induced metric of the inner solution on the cut. It adjusts the relative time normalization and the common angular velocity to match total spin and the mean timelike component of extrinsic curvature. It checks the original vacuum equations between grid nodes.
3. **At the join.** Compare the remaining extrinsic curvature point by point with the same outward normal on each side. This tests whether the two pieces can be part of one smooth metric. Their values on the cut alone cannot answer that question.

The cut is at $z=e^{-D}$ for the compactified radial coordinate $z=1-s/x$. Depth $D$ labels a numerical choice of cut. The main study moves from $D=3$ to 6, a factor of about 20 in $z$. Each auxiliary boundary problem is solved again at its own cut.

![Differences of normal derivatives on the two candidate joins](junction.png)

## Main numerical results

At $D=6$ the highest resolution uses radial degree 52 and 12 angular points after reflection. Curvatures are in units of the inverse AdS radius, with the Einstein residual in inverse radius squared. The last two columns of the table label the actual finite-amplitude examples.

| Test | $\tau=-6$ | $\tau=+4$ |
|---|---:|---:|
| Largest sampled induced-metric mismatch | $6.31\times10^{-12}$ | $2.71\times10^{-13}$ |
| Largest sampled outer $\operatorname{Ric}+4g$ component | $4.86\times10^{-6}$ | $1.42\times10^{-6}$ |
| Largest sampled DeTurck vector length | $1.78\times10^{-8}$ | $2.87\times10^{-9}$ |
| Variation in total angular momentum across six radii | $1.50\times10^{-10}$ | $8.18\times10^{-11}$ |
| Equatorial normal derivative of log Hopf length, inside | $-0.00277501$ | $-0.00272877$ |
| Same derivative, outside | $-0.14052048$ | $+0.07667557$ |
| **Equatorial difference** | **$-0.13774547$** | **$+0.07940434$** |
| **Largest sampled extrinsic curvature difference** | **0.42293732** | **0.20694805** |

The induced metric, charges and mean curvature are imposed conditions. The pointwise jumps are independent tests. In particular, the equatorial difference compares the proper rate of change of the same circle in both geometries. A radial coordinate change cannot remove it. The largest component is frame-dependent and is reported in the [specified common orthonormal frame](method.md#2-geometry-of-the-inner-cut).

**Controls.** At $D=6$ the exact Kerr metric compared to its own independently computed collar gave a largest jump below $9\times10^{-14}$. For the two non-Kerr profiles, the largest jump changed by less than $2\times10^{-7}$ between the two finest grids at this depth. Switching between two reference metrics or reducing the inner radial order from 12 to 8 at fixed grid also left the discrepancy. A separate one-sided finite difference of the circle lengths reproduced the signed equatorial values. An independent coordinate calculation of the full five-dimensional Ricci tensor agreed with the reduced physical residual to within $2\times10^{-12}$ on the sampled saved fields. These are tests of implementations and numerical stability, with no rigorous continuum error bound.

| Depth | Largest jump, $-6$ | Largest jump, $+4$ | Equatorial jump, $-6$ | Equatorial jump, $+4$ |
|---:|---:|---:|---:|---:|
| 3 | 0.3796 | 0.1861 | −0.1371 | +0.0787 |
| 4 | 0.4073 | 0.1984 | −0.1378 | +0.0789 |
| 5 | 0.4177 | 0.2052 | −0.1380 | +0.0791 |
| 6 | 0.4229 | 0.2069 | −0.1377 | +0.0794 |

[All main runs](matching.csv) · [Angular profiles](junction.csv) · [Grid and residual definitions](method.md#5-numerics-and-checks)

## What happened closer to the horizon

A direct single grid ending on the horizon gave deceptively small node residuals but large errors between nodes. We discarded it. A finite wall with every metric component fixed also gave large physical residuals near the wall. Replacing the two free base values with the gauge conditions and using log-radius collocation produced the main results above.

A further [continuation experiment](deeper.csv) reached $D=7,8,9$. This required a different predictor, and the branch identification becomes uncertain. The fitted time normalization for $-6$ rose from 1.14 at depth 6 to 8.76 at depth 9. The sampled outer Einstein residual reached $6.3\times10^{-4}$ at depth 9 on the finest grid for this example. At that depth the $-6$ equatorial jump was only $-0.00020$, while the maximum across all sampled components reached $0.960$. For $+4$ those two numbers were $+0.0788$ and $0.211$. A test using only the equator could give a misleading impression of a match.

None of this proves a limiting jump as the cut tends to the degenerate horizon. Newton iteration can select a different root at a nearby cut. The [subsequent continuation](branches/README.md#which-roots-belong-to-the-same-path) follows the time normalization and cut location together through two observed folds. We did not classify all outer roots, prove convergence of the radial Taylor solution, or exclude a different symmetry class. The residuals do not justify a general nonexistence theorem.

## Additional linear result

At the homogeneous Kerr seed $s=7/5$, the [interval-certified matching calculation](axes_transfer.md) excludes nonzero degree-four perturbations with bounded canonical horizon variables and smooth decaying canonical variables at infinity. This allows bounded fractional radial powers that the previous smooth Taylor argument omitted. It is a statement about the linearized problem at Kerr. It supplies no lower bound for the nonlinear jumps above.

## Reproduce

Use Python with assertions enabled. The development runs used Python 3.9, NumPy 2.0.2, SciPy 1.13.1, SymPy 1.14.0 and python-flint 0.6.0. The optional plot uses Matplotlib 3.9.4. Run from the PC-3461 root.

~~~sh
python3 -B research/exterior/nonlinear/audit.py
python3 -B research/exterior/nonlinear/verify.py --solve --deeper --plot
~~~

The first command reads the saved [negative-amplitude](outer_minus6.npz) and [positive-amplitude](outer_plus4.npz) node values, checks the coupled Newton derivative and repeats the independent comparisons. Each archive contains the coordinates, the nine [metric fields](method.md#1-unknowns-and-boundary-conditions) and the scalar normalization parameters. These are **outer pieces only**.

The second command regenerates the tables, arrays and plot. Omitting the flags retains the saved outer fields and runs the analytic, local and diagnostic checks. Numerical roots, timing and last digits can depend on the platform. The deep continuation is especially sensitive.

[Horizon input and normalization](axes.md) · [Local solution](shoot.md) · [Physical field equations and Komar test](gram.md) · [Exterior solver and matching](method.md) · [Linear certificate](axes_transfer.md)
