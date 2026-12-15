# A degree-four obstruction with transverse rotation allowed

**14 December 2026 · Conditional results for review**

Three arguments now exclude smooth matches in specific regimes while allowing both angular shifts. The near-Kerr argument explains why a fourth harmonic appears. Two finite-amplitude arguments give quantitative tests on actual wall or slab data. **No argument yet shows that every asymptotically AdS exterior of either finite horizon fails the tests.**

For a stationary, biaxial, circular Einstein metric in five dimensions with $\operatorname{Ric}=-4g$, compare two pieces with the same induced metric on a timelike cut. Use the horizon volume label $\mu$, transported to the cut, and direct both normals toward infinity. The diagnostic is
$$
 H=\operatorname{tr}K_{\rm out}-\operatorname{tr}K_{\rm in},\qquad
 \bar H=\tfrac12\int_{-1}^1 H\,d\mu,\qquad
 c_4=\frac92\int_{-1}^1 H P_4(\mu)\,d\mu .
$$
The trace is a geometric scalar. The projection uses the specified surface and angular labels. A smooth match requires $H=0$ pointwise. All tests below allow the transverse shift $V$ at its first free boundary order. None uses the [earlier extra decay condition](../obstruction.md).

## 1. What forces the sign near Kerr?

The [interface response calculation](response_bound.md) uses the full two-Killing system, matches the induced metric, and eliminates the free outer data and the relative position of the cut. At the even order-one seed it gives
$$
 |c_4-a(b)\tau|\le C\mathcal E,\qquad -0.098<a(b)<-0.081 .
$$
Here $b$ labels the seed cut, $\tau=(G'''/G)'(0)$ measures the horizon deformation, and $\mathcal E$ is an explicitly specified quadratic measure of deviations from Kerr. At fixed cut it is the square of a strong metric and chart norm. The uniform version includes an integral over the intervening throat. The interval proof covers a continuum of cuts including all seed depths $D\ge3$. The limiting coefficient as the cut approaches the horizon is **−0.095270719856656**.

In particular a sequence with $\mathcal E=o(|\tau|)$ cannot match smoothly. The estimate applies to individual pairs without assuming differentiability in a branch parameter. The bound on $a$ is certified. The geometric reduction and nonlinear remainder estimate are written arguments with no evaluated constant $C$. This does not give a finite-amplitude error estimate.

An [independent numerical test](calibration.py) solved the nonlinear boundary problems at $\tau=\pm0.1,\pm0.6$ on three grids at each of three depths. Define $S_h=(c_4(h)-c_4(-h))/(2h)$. The combination $(36 S_{0.1}-S_{0.6})/35$ cancels a quadratic error in the centered difference when a smooth expansion is valid.

| Depth | Predicted slope | Extrapolated at $44\times10$ | Absolute difference |
|---:|---:|---:|---:|
| 3 | −0.085076218 | −0.085076207 | $1.06\times10^{-8}$ |
| 6 | −0.094754592 | −0.094754563 | $2.86\times10^{-8}$ |
| 7.2 | −0.095115174 | −0.095115137 | $3.71\times10^{-8}$ |

The differences decrease with grid refinement in [all 36 solves](calibration.csv). This is a consistency check across two implementations. The finite differences do not verify the analytic error bound.

## 2. A finite-amplitude exclusion on the cut

The [wall identity and certificate](tube.md) use the inverse radial lapse, two derivatives of the log volume density and a meridional coordinate shift. The angular shifts cancel from the determinant exactly. An integration by parts controls the fourth moment without a pointwise bound on the derivative of the meridional shift.

The certificate permits independent convex mixtures of the three fitted exterior profiles per field and finite perturbations in the specified norms. There is no smallness assumption on $V,W$ or the torus shear $H_{\rm torus}$. The Einstein equations can of course change the other fields when these change.

| Horizon | Verified jump **if both sides meet the field bounds** | Observed range in the original six solves |
|---|---:|---:|
| $\tau=-6$ | $c_4>+0.2577$ | +0.61529 to +0.63184 |
| $\tau=4$ | $c_4<-0.1071$ | −0.36183 to −0.35523 |

[Ball arithmetic](tube.py) checks inclusion over the full angular interval for the six exact polynomial interpolants defined by [stored grid arrays](tube.npz). It also checks inclusion of the **limiting** inner fields of the two certified horizons. Thus any smooth extension must leave the corresponding outer sets at sufficiently deep cuts in the specified gauges. These checks do not bound the distance to an exact solution of the exterior equations or prove that the exact inner collar remains in the set all the way out to the experimental wall.

## 3. A finite-amplitude test using only the outer lapse and spatial geometry

The [normal volume comparison](flux.md) uses a slab of parallel timelike walls. Let $\ell$ be outward proper distance, $U$ the induced volume density relative to its value on the initial wall, $N$ the lapse, $\gamma$ the spatial metric within the wall and $\widehat R=R(\gamma)-2\Delta_\gamma N/N$. Use $w=1+\alpha P_4\ge0$, $\langle f\rangle=\tfrac12\int f\,d\mu$, and $m=\langle wU\rangle$. Define $C(\ell)=\cosh(\sqrt{14}\ell)$ and $S(\ell)=\sinh(\sqrt{14}\ell)/\sqrt{14}$. For any regular slab of width $L>0$ put
$$
 \Psi_w(L)=\frac{m(L)-C(L)}{S(L)}
 -\int_0^L\frac{S(L-\ell)}{S(L)}\,
          \big\langle wU(2+\widehat R)\big\rangle\,d\ell .
$$
This uses no normal derivatives at the outer face of the join and requires no curvature floor. Equation (4) of the [comparison proof](flux.md#comparison-theorem) gives the exact implication
$$
 \bar H+\frac{\alpha c_4}{9}\ \le\
         \Psi_w(L)-\langle w\operatorname{tr}K_{\rm in}\rangle .
$$
The difference between the right and left sides is a nonnegative weighted integral of the square of the angular gradients of the two shifts. No estimate on those shifts is needed.

The adapted inner trace tends to $2/\sqrt G$ by [the horizon calculation](tube.md#4-membership-at-the-exact-horizon-limit). The same binomial series and uniform remainder bound used there apply to the weighted averages because $w\ge0$ has mean one. [The checker](tube.py) encloses the limiting weighted averages as follows.

| $\tau$ | $\alpha$ | Certified limiting inner average | Necessary $\Psi_w(L)$ at sufficiently deep cuts |
|---:|---:|---:|---:|
| −6 | −1 | $(3.848039,3.848041)$ | $>3.848$ |
| +4 | $7/3$ | $(3.833933,3.833935)$ | $>3.8339$ |

These necessary inequalities apply to **every smooth completion** under the stated horizon and normal collar assumptions, for every width for which the slab is regular. The depth at which the inequalities begin may depend on the solution. At any finite cut the same tests apply whenever the inner averages exceed the displayed lower thresholds.

For $L=0.1$ the [original closures](flux.csv) and the [additional solves enforcing $\bar H=0$](flux.mean.csv) gave the following ranges at $52\times12$. The inner averages at the experimental cuts are numerical estimates of 3.848865 and 3.835264.

| $\tau$ | $\Psi_w$ original | $\Psi_w$ zero mean | $c_4$ zero mean |
|---:|---:|---:|---:|
| −6 | 3.78382–3.78598 | 3.77870–3.78053 | +0.61516 to +0.63161 |
| +4 | 3.74343–3.74562 | 3.74147–3.74318 | −0.36178 to −0.35519 |

For example, **if** the inner averages exceed the two necessary thresholds and the corresponding outer values are at most 3.79 and 3.75, a zero-mean match must have $c_4>0.522$ and $c_4<-0.3236$ respectively. Both exclude smooth joining. The slab comparison is an exact nonlinear statement. Evaluating $\Psi_w$ on these floating-point solutions is numerical. The tables store it as **bound + kin − spatial**. A different global branch may satisfy the necessary inequalities.

## 4. Why the round end cannot settle the sign by itself

[The independent boundary construction](boundary.md) gives local analytic vacuum solutions near round conformal infinity with either sign or zero of the fourth scalar moment on a chosen sufficiently distant geodesic cut. The complete energy and angular momentum density functions can be held fixed, even with transverse rotation. The free spatial part of the normalizable data changes the answer. The construction uses [analytic convergence of the boundary expansion](https://www.math.stonybrook.edu/~anderson/adsdyn3.pdf#page=4).

The cuts in that construction do not share the prescribed deep-wall metric. These are exterior collars only. They do not contradict the interface obstruction or give a black-hole exterior.

## What is still needed

The missing implication is a **global estimate** transporting the round boundary condition and the prescribed induced metric into bounds on the exterior contribution at a deep wall. For example, a uniform upper bound on $\Psi_w$ below the limiting inner average along arbitrarily deep cuts would suffice, provided the regular slabs exist. We currently have observations on the computed branches and no such estimate for arbitrary exteriors. No horizon-to-infinity solution or general nonexistence theorem is claimed.

## Reproduce

Use the [parent dependencies](../../README.md#reproduce) with assertions enabled. From the PC-3461 root run

~~~sh
python3 -B research/exterior/nonlinear/branches/degree4/verify.py
python3 -B research/exterior/nonlinear/branches/degree4/verify.py --solve
~~~

The first command runs the interval and symbolic checks, certifies the stored interpolant inclusions, and checks the archived numerical comparisons. The second also recomputes the floating-point experiments and replaces the derived tables and interpolation data in this directory. The continuum geometric arguments have not been formalized in Lean or externally refereed.
