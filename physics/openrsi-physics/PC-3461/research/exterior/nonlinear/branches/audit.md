# Does the choice of matching conditions hide a smooth solution?

**Numerical conclusion.** All six roots of the [fixed-depth search](hunt.csv) fail an additional scalar test. The Lorentzian mean curvature of their joining surfaces differs between the inner and outer solutions. The difference has a large degree-four component of the same sign for each root of a given horizon. At depth 6 the mismatch also survives five replacements for the original scalar closure and a change of the joining surface itself. These tests use floating point and a finite set of roots. They cannot exclude all other solutions.

## A frame-independent discrepancy

Let $K^\pm$ be the two extrinsic curvatures of the same timelike joining surface, with **both** unit normals pointing from the horizon toward infinity. The superscript $+$ denotes the outer solution. We compare
$$
 h=\operatorname{tr} K^+ - \operatorname{tr} K^-,
 \qquad c_4=\frac92\int_{-1}^1 P_4(\mu)\,h(\mu)\,d\mu .
$$
The trace uses signature $(-+++)$ and includes the meridional curvature. The scalar $h$ is independent of the choice of frame. The moment $c_4$ uses the fixed horizon volume labels transported along the Gaussian null rays. The value of a moment may depend on how an interface is chosen and labelled. A smooth match must give $h=0$ pointwise and hence $c_4=0$ for every such choice.

Write $E^2=\tfrac12\int\sum_{a,b=0}^3 |\Delta K_{\widehat a\widehat b}|^2\,d\mu$ in corresponding orthonormal frames, including both copies of each off-diagonal component. This positive norm depends on the frame. But $|h|\le 2(\sum_{a,b}|\Delta K_{\widehat a\widehat b}|^2)^{1/2}$ by the trace formula, and the mean square of $P_4$ is $1/9$. Thus
$$
 E\ge |c_4|/6 .
$$
The same inequality holds for the positive quadrature used here because it integrates $P_4^2$ exactly. This mathematical inequality supplies no rigorous enclosure of the numerical inputs.

[All six root checks](audit_roots.csv) use the stored coarse roots and independent refinements with radial reference power 3, ordered by increasing clock scale. At $44\times10$ the results are

| $\tau$ | Depth | Root | $c_4$ | $E$ | $E$ after linearized spin-preserving fit |
|---:|---:|---:|---:|---:|---:|
| −6 | 7.20 | 0 | +0.622826 | 0.306655 | 0.306618 |
| −6 | 7.20 | 1 | +0.631837 | 0.338619 | 0.337528 |
| −6 | 7.20 | 2 | +0.615290 | 0.344910 | 0.342601 |
| +4 | 6.75 | 0 | −0.358658 | 0.179788 | 0.179782 |
| +4 | 6.75 | 1 | −0.361829 | 0.205732 | 0.204732 |
| +4 | 6.75 | 2 | −0.355226 | 0.230461 | 0.227530 |

In these six checks the largest absolute change in $c_4$ between $32\times8$ and $44\times10$ was below $5\times10^{-6}$. At $44\times10$ the largest sampled outer Einstein residual was $1.36\times10^{-4}$ or less. The main fixed-depth search separately checks higher-resolution metrics and a change of reference.

## Varying the two matching parameters

We retain the [induced data, asymptotic boundary and field equations](../method.md). In all depth-6 comparisons the total angular momentum is fixed to its horizon value. One remaining scalar equation determines the second parameter. Changing this equation may reduce some components of the mismatch at the expense of others. A truly smooth match would solve every choice simultaneously.

The [projection comparison](audit_projections.csv) replaces the equation on the mean timelike curvature jump by each of the following.

* **Polar and central.** Multiply the integrand by $1+1.5P_4$ or $1-P_4$, respectively, two nonnegative weights. These labels distinguish the weights near the axis.
* **Equatorial.** Require the interpolated $\Delta K_{\widehat t\widehat t}$ to vanish at zero. The Legendre reproducing kernel evaluates the interpolant through the Gauss nodes. On the finest grid the actual component evaluated directly at the equator was smaller than $1.6\times10^{-10}$ in magnitude for both profiles. Hopf jumps there still measured $-0.13613$ and $+0.08020$.
* **Mean trace.** Set the average of the full scalar $h$ to zero.
* **Tangent.** Require the jump to be orthogonal to the baseline charge-preserving sensitivity direction in the positive norm above.

At $44\times10$ the ranges over all six choices, including the original mean timelike condition, were

| $\tau$ | $c_4$ | $E$ | Largest sampled component jump |
|---:|---:|---:|---:|
| −6 | +0.61714 to +0.62390 | 0.30566 to 0.33562 | 0.34088 to 0.47343 |
| +4 | −0.36004 to −0.35749 | 0.17910 to 0.20473 | 0.18755 to 0.23315 |

The six choices are deliberately near the same numerical roots, seeded by the saved depth-6 fields. They do not constitute independent searches for other branches.

For the [linear sensitivity test](audit_tangent.csv), let $a=\log\lambda$, with $\lambda$ the relative clock, and $w$ the relative angular velocity. Solve the linearized interior and gauge equations with unit perturbations of $a$ and $w$. Complex-step differentiation gives the corresponding wall jump vectors $S_a,S_w$ and the total angular momentum derivatives $J_a,J_w$. The normalized combination proportional to $S_a-(J_a/J_w)S_w$ gives the tangent projection above. We also minimize the RMS norm of the affine approximation $\Delta K+S_a\delta a+S_w\delta w$ over both real parameters, with and without the charge restriction.

| $\tau$ | Original $E$ | Linear fit ignoring spin | Linear fit fixing spin | Nonlinear tangent projection |
|---:|---:|---:|---:|---:|
| −6 | 0.305717 | 0.305441 | 0.305658 | 0.305658 |
| +4 | 0.179117 | 0.179056 | 0.179105 | 0.179105 |

At the tested roots the two adjustable scales therefore lie in poor directions for cancelling this mismatch. The linear fit is local. It is **not** a lower bound over the nonlinear solution space.

## Changing the shape of the cut

[The tilted-cut calculation](audit_cut.csv) changes the physical Gaussian null graph to
$$
 R_\epsilon(\mu)=R_0(\mu)\exp(\epsilon P_4(\mu)),\qquad \epsilon=\pm0.01
$$
at depth 6. This changes the prescribed inner metric and derivatives and requires a fresh nonlinear solve. The algorithm continues in $\epsilon$ from zero in steps of 0.002, then refines the angular and radial mesh. The initial time-average and spin constraints are kept. The two signs at $44\times10$ give the following ranges.

| $\tau$ | Largest sampled component jump | $c_4$ |
|---:|---:|---:|
| −6 | 0.42148 to 0.42450 | +0.61889 to +0.62563 |
| +4 | 0.20634 to 0.20760 | −0.35931 to −0.35685 |
| Kerr control | below $2\times10^{-9}$ | magnitude below $5\times10^{-10}$ |

The tilted Kerr control requires a nontrivial coordinate solve. The largest sampled outer Einstein residual was below $10^{-7}$ there. Larger tilts on the coarse grid could give large physical residuals or fail the Newton correction, so no large-tilt conclusion follows.

## Independent geometric checks

The projection code uses the explicit orthonormal frame dual to the metric factors in [the method](../method.md), separately on each side. This checks the comparison against the original common-frame Cholesky computation when the induced metrics agree. The clock scaling cancels in the inner orthonormal components. For a unit normal in the orbit space, $K_{\widehat t\widehat t}=-n(\log N)$ follows by differentiating the Killing Gram matrix at fixed tangent vector. Similarly $K_{\widehat\psi\widehat\psi}=n(\log\sqrt{g_{\psi\psi}})$. A change of radial parametrization preserves these derivatives when the normal is normalized.

The scalar Gauss equation is a separate constraint on each side,
$$
 R_{\rm wall}+12=(\operatorname{tr}K)^2-K_{ab}K^{ab},
$$
since the normal is spacelike and $\operatorname{Ric}=-4g$. To evaluate the left hand side independently, remove the tangential Killing cross terms along the one-dimensional wall quotient. In meridional proper length $\ell$ the induced metric is $d\ell^2+G_{AB}d\xi^Ad\xi^B$ with Gram matrix $G$. For $\sigma=\log\sqrt{-\det G}$ and dots denoting $d/d\ell$, the connection gives
$$
 R_{\rm wall}=-2\ddot\sigma-\dot\sigma^2-\tfrac14\operatorname{tr}[(G^{-1}\dot G)^2] .
$$
The code differentiates the pulled-back fields including both derivatives of the graph. Across all $44\times10$ rows in these three studies the largest sampled scalar Gauss residual was below $5\times10^{-11}$ inside and $1.7\times10^{-5}$ outside. This tests each piece separately. The scalar constraint can hold on both sides while their extrinsic curvatures disagree.

## Reproduction

Run directly in this directory with the [parent dependencies](../README.md) and assertions enabled. The last command uses the stored [root arrays](hunt_roots.npz).

~~~sh
python3 -B audit.py
python3 -B audit_cut.py
python3 -B audit_roots.py
~~~

The runs regenerate the four CSV tables. Grid labels and the original physical residual columns follow the [parent definitions](../method.md#5-numerics-and-checks). Here **trace_P4** is $c_4$, **trace_max** and **trace_eq** give the largest absolute sampled and signed equatorial scalar jumps, and **P4_tt**, **mean_tt**, **tt_eq** describe the timelike component. The Gauss maxima use $2m+4$ Gauss–Legendre samples for angular size $m$.
