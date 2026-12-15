# Can a non-Kerr throat have an asymptotically AdS exterior?

**14 December 2026 · Research notes for independent review**

**Exact Kerr control.** The [computer-assisted proof](kerr_evans/README.md) establishes a growing biaxial gravitational mode on extremal equal-spin Kerr–AdS₅ at $s=7/5$. Its rate is approximately $0.00282020163615$ in the round boundary clock. An [independent radial calculation](kerr_master/README.md) reproduces it. A [variational calculation](kerr_variation/README.md) finds smooth compact initial data of negative canonical energy.

**Global perturbations.** The [targeted search for biaxial growth](qnm_invariant/README.md) finds numerical evidence that the slow Kerr mode continues to three non-Kerr exteriors. The [global spectrum calculation](qnm/README.md) also finds a separate rotating instability on those examples and on the Kerr control. The earlier [damped frequencies](qnm/damped.csv) remain part of the spectrum. The deformed examples lack a continuum existence proof. Nonlinear stability remains open.

**Numerical exteriors.** The [finite-amplitude calculation](finite/README.md) matches a smooth horizon collar to a deformed boundary. It includes saved metrics, an independent outward integration, [stationary perturbations at fixed source](fixedsource/README.md) and [short-time gravitational waves](finite/pulse.md). The evidence is numerical and leaves continuum existence and stability open.

**Deformed boundary.** The [driven exterior calculation](driven/README.md) allows the conformal metric to change. The smooth response requires a varying lapse and spatial geometry in addition to rotation. The exterior equations admit a formal solution in amplitude at three seeds. The induced rotation is computed through second order at the first two. Convergence remains open.

## Einstein-static boundary

The answer for the two individual non-Kerr horizons remains open. The main result here is an obstruction to constructing such black holes by smooth bifurcation from equal-spin extremal Kerr–AdS₅. It concerns stationary, biaxial vacuum solutions with a smooth degenerate horizon and the standard Einstein-static conformal boundary on the spherical cover. It is independent of the [time-dependent perturbation study](../reconstruction/README.md).

The [nonlinear boundary value calculation](nonlinear/README.md) and [additional branch search](nonlinear/branches/README.md) found three numerical solutions at a chosen cut for each finite example. All six have curvature jumps. A [conditional nonlinear obstruction](nonlinear/branches/obstruction.md) excludes exteriors with sufficiently suppressed transverse rotation. The [near-Kerr estimate](nonlinear/branches/quadratic.md) handles certain sequences without assuming differentiable dependence on a parameter.

The [degree-four obstruction with transverse rotation allowed](nonlinear/branches/degree4/README.md) derives a sign near Kerr and finite-amplitude exclusions under explicit bounds on the matching data. The global estimate needed to treat all possible exteriors is still missing.

## What the exterior calculation shows

A deformation can be smooth at the horizon and solve the linearized Einstein equations throughout the exterior, yet impose a rotation at infinity that depends on latitude. The usual global AdS boundary condition forbids that rotation. Only a constant change of rotating frame is available for each of the two angles.

At the homogeneous order-$n$ seed let $s=r_+^2/L_{\mathrm{AdS}}^2=(n+1)(n+6)/10$. Write $\alpha$ for the fractional warp variation in Legendre degree $\ell=n+3$. The forced degree-$\ell$ coefficient of the time–Hopf component of the boundary metric, in unit-radius conventions, is
$$
 3(1+3s)\sqrt{\frac{1+2s}{2s}}\ \alpha .
$$
The angular profile in that expression is measurable at fixed Hopf circumference. It survives a change of radial coordinate. A first-order departure along the non-affine branch has $\alpha\ne0$.

| Scope | Result | Where to check |
|---|---|---|
| Every homogeneous bifurcation seed | A smooth stationary family transverse to Kerr cannot keep the standard conformal boundary fixed. | [Necessary equations and smoothness](matching.md) · [Exact solution](response.md) · [Direct five-dimensional check](bulk_check.py) |
| Seeds $n=0,1,4$ | Even a departure at a higher finite family Taylor order is excluded. In particular this excludes families analytic in their horizon data at these seeds. | [Family argument](families.md) · [All radial orders at the seeds](local_seeds.md) |
| Almost every parameter in a sufficiently small non-affine family about each of those three seeds | The stationary equations admit a unique formal radial expansion to every order after fixing the trace. Convergence is unknown. | [Nonresonance and analytic dependence](local_seeds.md) |
| Specific order-one throats $\tau=-6,4$ | Radial Taylor coefficients exist and are unique through order 12 in the chosen gauge. Cuts close to the horizon can be made untrapped. | [Interval proof](local.md) · [24 bounds](local_certificate.csv) · [Numerical first derivatives](local.csv) |
| Any non-affine throat in this class | Under additional symmetry-extension and interior regularity assumptions the connected rotational symmetry of its boundary stress is exactly the two-torus. The boundary metric may still be round. | [Global argument and hypotheses](global.md) |

Here $\tau=(G'''/G)'(0)$ in the normalized near-horizon volume coordinate. The exact backgrounds used for the two finite-amplitude tests are the ones in the [spectrum audit](../spectrum/audit.md). They have equal angular momenta. The stress result concerns the response of the state at infinity, whereas the explicit linear obstruction concerns the boundary metric itself. An inhomogeneous stress is compatible with a round metric.

## What remains possible

The calculation gives neither a global nonlinear exterior nor a general proof of nonexistence. It leaves open isolated or disconnected exteriors, non-affinity flat in the family parameter, bifurcation from unequal spins, and limits losing the assumed regularity or symmetries. A change of boundary geometry defines another problem. The linearized solution exhibited here for that problem has no accompanying nonlinear existence claim.

The [direct nonlinear matching study](nonlinear/README.md) now covers both finite examples. It constructs approximate outer pieces with round boundary data. The induced metric and total spin agree at a finite cut, but the normal derivatives disagree. Neither candidate pair gives a smooth black hole. A [separate linear certificate](nonlinear/axes_transfer.md) excludes even bounded fractional powers in the order-one seed's degree-four channel under its stated end conditions.

## Reproduce

From the PC-3461 root run

~~~sh
python3 -B research/exterior/verify.py
~~~

Use Python with assertions enabled. Tested with Python 3.9, SymPy 1.14.0, python-flint 0.6.0, NumPy 2.0.2 and SciPy 1.13.1. The [driver](verify.py) runs offline in separate processes and regenerates the two local CSV files. It uses the existing spectrum profiles and contraction checks. The full replay takes a few minutes on the development machine.

* [matching.py](matching.py), [response.py](response.py) and [lift.py](lift.py) check the reduction, the indicial polynomial, the radial solution, horizon cancellations and boundary response in exact arithmetic. [bulk_check.py](bulk_check.py) independently contracts the five-dimensional Christoffel symbols and their variations in rational functions, with all parameters symbolic.
* [durkee_reall.py](../durkee_reall.py) and [local_seeds.py](local_seeds.py) cover the homogeneous angular determinant and the integer nonresonance tests. The latter uses Arb enclosures for the logarithmic inequalities.
* [local_certify.py](local_certify.py) and [global_checks.py](global_checks.py) use interval arithmetic for the two specified horizons. [local.py](local.py) supplies a separate floating-point illustration.

The geometric reductions, estimates in the notes, uniqueness arguments and regularity hypotheses require mathematical review. These new exterior results have no Lean verification.
