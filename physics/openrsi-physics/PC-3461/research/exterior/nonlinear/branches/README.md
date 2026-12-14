# Additional exterior branches and the curvature mismatch

**14 December 2026 · Numerical study and two conditional mathematical results**

We found **three distinct numerical solutions of the outer boundary problem at the same cut for each non-Kerr horizon**. Two meet at a turning point as the cut moves. None of the six gives a smooth join. Allowing the cut to move until the equatorial Hopf derivative matches also fails for both examples. **The existence of either complete black-hole exterior remains open.**

The calculation is for the stationary, biaxial, circular vacuum problem in five dimensions, with the spherical angle lattice and a round global AdS boundary. The nonlinear solves retain the reflection symmetry of the two [order-one horizon profiles](../axes.md). Units have $L_{\rm AdS}=1$. The two analytic results below have their own hypotheses. All of this work is outside Lean.

**Follow-up with both angular shifts allowed.** The [degree-four obstruction](degree4/README.md) gives the forced scalar response near Kerr, an interval exclusion around the computed outer data, and a volume inequality for any smooth completion on a regular normal slab. We also repeated all six solves with zero mean scalar jump. Their fourth moment persisted.

## What the additional solutions change

At fixed depth $D$ the [boundary problem](../method.md) prescribes the induced metric on a timelike joining surface at $z=e^{-D}$. The exterior has nine metric functions, a relative clock scale and a rotation parameter. The solver matches the total Hopf angular momentum and the average timelike component of the extrinsic curvature. A smooth join requires **every** component of the second fundamental form to agree pointwise, with the normal pointing toward infinity on both pieces.

The [nonlinear search](hunt.md) used two directions of high sensitivity to start new Newton solves. Root numbers increase with clock scale at each chosen depth. The columns below give the largest sampled component jump, the degree-four Legendre coefficient $b_4$ of the Hopf component jump, and the degree-four coefficient $c_4$ of the **scalar** mean-curvature jump. All differences are outer minus inner. The moments use the horizon volume label transported to the cut.

| $\tau$ | $D$ | Root | Clock | Largest jump | $b_4$ | $c_4$ |
|---:|---:|---:|---:|---:|---:|---:|
| −6 | 7.20 | 0 | 1.455367 | 0.382788 | −0.363251 | +0.622826 |
| −6 | 7.20 | 1 | 1.550411 | 0.607713 | −0.369047 | +0.631837 |
| −6 | 7.20 | 2 | 1.607197 | 0.262075 | −0.359128 | +0.615290 |
| +4 | 6.75 | 0 | 1.102655 | 0.227677 | +0.212705 | −0.358658 |
| +4 | 6.75 | 1 | 1.140251 | 0.164016 | +0.214478 | −0.361829 |
| +4 | 6.75 | 2 | 1.189008 | 0.387269 | +0.210265 | −0.355226 |

The [main comparison](hunt.csv) uses $52\times12$ with a separate [scalar check](audit_roots.csv) at $44\times10$. The largest sampled outer Einstein residual at the six finest roots was below $1.1\times10^{-5}$. Changing the reference metric and grid gave differences below $2\times10^{-5}$ in the main jump diagnostics. The equatorial normal derivatives of the same circle distinguish all three solutions for each horizon. They are insensitive to a change of radial coordinates. The trace gives an independent test that avoids choosing a timelike frame. In the [audit's norm](audit.md), the RMS mismatch is at least $|c_4|/6$. This inequality is exact, while the input values here are numerical.

Changing the root can reduce the largest component substantially. It changes $|c_4|$ by less than 3% of its smallest observed value at either cut. Five other scalar matching conditions and two small tilts of the surface at $D=6$ also left the scalar mismatch. The tilted Kerr controls matched to within $2\times10^{-9}$. See the [independent geometric audit](audit.md). The [reflection-odd linear test](hunt.md#reflection-odd-test) found no kernel on either of two grids at these roots. A nonlinear reflection-breaking branch remains possible.

## Which roots belong to the same path?

![Continuation through the two turning points and the remaining jumps](branches.png)

The upper panels separate branches by the degree-two coefficient of the Hopf jump. Each dashed line crosses the observed paths three times. The lower panels give the largest sampled component jump. A crossing of two lines in the lower panels only indicates equal sizes of a diagnostic.

* From the corrected $D=6$ seed, continuation reaches **root 1** for each profile.
* Starting at **root 0** and moving to smaller depth, the curve turns and comes back to the same depth at **root 2**. The other direction from root 0 continues to larger depth.
* Consequently the three roots at a given depth lie on **two observed curve segments**. They are solutions of a problem with a movable auxiliary wall. They do not establish three black-hole families or the number of connected components of the full solution space.

[Continuation code](continuation.py) · [Driver](trace_branches.py) · [Path samples](paths.csv) · [Crossing checks](crossings.csv) · [Fold refinements](folds.csv)

The fixed-depth Newton predictors can change paths. In particular, the quarter-step route from $D=6$ to $6.75$ for $+4$ in [the search](hunt.py) ends on root 0. The continuously traced route reaches root 1. The smaller-step route used to seed the $-6$ search reaches root 1. There is no assignment here for every point of the [earlier deep exploration](../deeper.csv).

We used pseudo-arclength continuation. Write $F(X)=0$ for the discretized interior, gauge and two additional matching equations, where $X$ includes all free fields, clock, shift and depth. Form the tangent $T$ from $DF\,T=0$ with unit weighted norm and positive overlap with the preceding tangent. The weights are in **Arc.scale**. Predict $X+hT$ and correct by Newton iteration on the hyperplane normal to $T$ there. Steps are reduced on poor convergence, large corrections or a sharp turn. Derivatives use the solver Jacobian and complex steps for the two scalars, with a centered difference of step $4\times10^{-5}$ in depth.

The $22\times6$ paths have 127 recorded points, including the shared starting points. The trace starts from the earlier $D=6$ arrays or root 0 and stops after exceeding $D=7.55$ or clock 2.05. Interpolating each crossing back to the reference depth and solving again at fixed depth reproduced the target arrays to within $3\times10^{-9}$ in maximum absolute difference. The minimum observed $|b_4|$ exceeded 0.35 for $-6$ and 0.20 for $+4$. The largest sampled outer Einstein residual along the coarse curves reached 0.016. The coarse plot is for following branches. The more accurate measurements use fresh solves at selected points.

For the fold solve $F=0$ with $T_D=0$. The bordered linear system for the tangent is reused to estimate the second derivative in the tangent direction. Along the solution this uses $DF\,X''=-D^2F[T,T]$. At a stationary depth the freedom to add a multiple of $T$ to $X''$ does not affect its depth component. We checked the positive second derivative with centered steps $5\times10^{-4}$ and $2.5\times10^{-4}$. The fold locations and jumps are numerical estimates.

| $\tau$ | $D$ at $22\times6$ | $D$ at $44\times10$ | $D$ at $52\times12$ | Finest jump | Finest outer Einstein residual |
|---:|---:|---:|---:|---:|---:|
| −6 | 7.147278 | 7.1357585 | 7.1357576 | 0.311527 | $7.1\times10^{-5}$ or less |
| +4 | 6.708757 | 6.7099377 | 6.7099377 | 0.283766 | $1.6\times10^{-5}$ or less |

## Matching one more quantity exactly on the grid

We next used the depth itself as a free parameter to zero the difference of the outward derivatives of $\log\sqrt{g_{\psi\psi}}$ at the equator. At each secant step we solved the coupled boundary problem again. We selected the high-clock arm from root 2 for $+4$ and the earlier depth-9 seed for $-6$. We repeated the search on each refined grid. The two derivatives use their own unit normals and circle lengths.

| $\tau$ | Fitted $D$ at $52\times12$ | Equatorial Hopf jump | Equatorial trace jump | $c_4$ | Largest jump | Outer Einstein residual |
|---:|---:|---:|---:|---:|---:|---:|
| −6 | 9.016630 | $-1.43\times10^{-10}$ | −0.09384 | +0.647102 | 0.960895 | $6.39\times10^{-4}$ |
| +4 | 6.828288 | $+1.59\times10^{-11}$ | +0.03342 | −0.353704 | 0.466317 | $2.10\times10^{-5}$ |

Thus even **on the same equatorial orbit**, the trace rejects these additional matches. The negative-amplitude cut is particularly deep. At $44\times10$ the fitted depth there was 9.016682, and the largest jump was 0.960895. The near-zero tuned values measure solver convergence. Their digits are not error bars for continuum solutions.

[Equator solver](equator.py) · [Eight grid results](equator.csv)

## What can be excluded analytically?

**At finite amplitude, with a restriction on rotation.** Write the local angular shift as $Wm_\psi+V m_\phi$ in the nonrotating boundary frame. The two primitive shifts differ by $V$. The [nonlinear obstruction](obstruction.md) shows that if $V=O(r_{\rm FG}^{-18})$ with a smooth expansion in $r_{\rm FG}^{-2}$, the round boundary response has a transitive $U(2)$ symmetry. This uses the circular equations, regular axes and nonzero Hopf charge. Under [the global continuation hypotheses](../../global.md#a-necessary-condition-on-the-boundary-stress), such symmetry is incompatible with a non-affine horizon. The result includes the case of equal local angular shifts everywhere. The note gives a shorter proof for that case with these horizon rods, and an exact polynomial check for the more general decay condition.

A possible exterior must therefore have a nonzero coefficient of $V$ at some even inverse power from 4 through 16. Equal total spins alone allow this. In fact the [asymptotic test](hunt_stress.md) found a nonzero leading $r_{\rm FG}^{-4}$ coefficient on all six outer candidates. At $\mu=1/2$ the estimated absolute values range from 0.00458 to 0.04551. The observed rotation thus lies outside the excluded class. This check is important for interpreting the theorem.

**Near the equal-spin Kerr seed.** The [quadratic estimate](quadratic.md) gives $|\tau|\le C\delta^2$ for a sufficiently close exact solution, with a strong norm $\delta$ of the exterior in specified horizon and boundary gauges. It uses the [interval-certified homogeneous transfer](../axes_transfer.md) to bound the degree-four response in the presence of a quadratic error. This excludes sequences with $\delta=o(\sqrt{|\tau|})$, even without smooth dependence on a branch parameter. Neither the norm bound nor the unspecified neighborhood yields a finite-amplitude exclusion here.

## What remains open

The [new scalar tests](degree4/README.md) allow nonzero transverse frame dragging. We still lack global bounds putting every candidate into an excluded region. The search is finite and has no rigorous continuum error bound. We have no exhaustive list of outer roots, convergence theorem for the horizon Taylor series at the wall, or proof that all possible exteriors are represented by these boundary data.

## Reproduce

Use the [parent dependencies](../README.md#reproduce) with assertions enabled. Run from the PC-3461 root.

~~~sh
python3 -B research/exterior/nonlinear/branches/verify.py
python3 -B research/exterior/nonlinear/branches/verify.py --solve --plot
~~~

The first command repeats the endpoint algebra, interval transfer and rotation obstruction checks, evaluates the six stored coarse roots, and checks the archived tables. The second also recomputes the nonlinear search, continuation, equator solves, rotation estimates, parity and matching tests, then redraws the figure. It overwrites the derived files in this directory. Newton convergence and last digits can vary with the numerical libraries. Neither command formally checks the written analytic arguments.
