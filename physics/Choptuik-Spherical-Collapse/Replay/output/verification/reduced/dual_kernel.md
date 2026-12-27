# Refined dual field and source checks

[Raw ranges, eight matrix fields and forcing](dual_kernel.py) ·
[Field results](dual_kernel.json) · [Propagated tubes](dual_kernel_trajectory.py) ·
[Trajectory results](dual_kernel_trajectory.json) · [Tests](../../../tests/test_reduced_dual_kernel.py)

The [earlier scalar field audit](../audit/signed/fields.py) samples ordinary
clock and negative strips. The refined dual run uses a distinct arithmetic.
These checks cover the full 129 slabs and 512 closed radial cells per slab.

| Quantity | Independent comparisons |
|---|---:|
| Real polynomial ranges | 462,336 |
| Jacobian field boxes | 528,384 |
| Source upper bounds | 132,096 |
| Seven field errors on two propagated trajectories | 924,672 |
| Three differentiated estimates on two trajectories | 396,288 |
| Derivative jump charges | 516 |
| Scalar derivative updates | 516 |
| Terminal caps used in the slope calculation | 8 |

All comparisons passed. The eight field arrays match the inputs of the
[downward Jacobian calculation](jacobian_kernel.md). The zero-radius
source was used twice per slab. Repeating its raw binary64 bytes in that
order gives the same digest as the [propagation run](transport_kernel.py).
The first and second trajectories use the trial and conditionally
enlarged directions described in [entry](entry.md).

## Starting intervals

Use the five authenticated integer proposals and 16 residuals from
[the coefficient calculation](shape_residual.md). The first two orders
have the same exact integer units there, with the tangent scaled by
\(2^{-14}\). Sum absolute Laurent and time coefficients for each of
the seven tangent radii. For the three needed radial derivatives of
\(l,n,k\), differentiate both orders exactly and sum the masses.

For the real fields let \(N=512\) and use the midpoint
\(x_i=(2i+1-N)/N\) in the shifted Chebyshev variable. Compute
\(N^j T_j(x_i)\) by the integer recurrence and check the remainder
on conversion to units of \(2^{-80}\). On the whole cell let
\(M=N|x_i|+1\) and \(b=\lceil N/\sqrt{N^2-M^2}\rceil\),
using 272 when \(M=N\). The per-coefficient error is bounded by
\[
 2^{-80}+\min(2,j^2/N,jb/N).
\]
Indeed \(|T_j'|\le j^2\) and \(|T_j'|\le j/\sqrt{1-x^2}\).
The term 2 follows from \(|T_j|\le1\). Add the masses weighted by
these errors to the absolute sum of all nonconstant time powers at
the midpoint. Compare the resulting interval with the original
binary64 cell as exact dyadics. This argument includes both time
faces and the axis.

## Constraints and forcing

Use the dual norm \(|v_0|+|v_1|\). Lower-case letters here denote
proposal norm bounds, including the tangent radius. Denote the true
errors in the log density and transported scalar by \(z,m\), and let
\(r\) denote the [residual ceilings](shape_residual.json) with the
corresponding subscripts. For a nonnegative input \(v\), \(A_p v\)
means an upper bound for \(\int_0^1 u^p v(uy)\,du\).
For every piecewise constant cell sequence, form
\[
 s_i=\sum_{j<i}v_j((j+1)^{p+1}-j^{p+1}),\qquad
 a_i=s_i/((p+1)i^{p+1}),\qquad a_0=v_0/(p+1).
\]
Use the maximum of the two edge values on a cell. Inside the cell
the average is a constant plus a multiple of \(y^{-p-1}\), hence
monotone. Apply the same rule to the negated lower endpoints for signed
averages. All moment weights are exact. The checker rounds selected
bounds outward on a \(2^{-320}\) lattice and evaluates exponentials
with 384-bit Arb upper endpoints.

The reciprocal norm bounds \(1/l_*,1/k_*\) use the real lower endpoint
minus the tangent radius and current field error. This follows by
expanding the dual inverse and bounding the linear term by the
geometric series. The checker enforces positive floors. It uses
\[
 e_l=l(e^z-1),\quad e_k=A_0 e_l+r_k,\quad
 e_w=(m+w e_l+r_w)/l_*,
\quad e_n=\frac{A_1[(k+e_k)e_w+w e_k]+r_n/2+n[(k+e_k)^2-k^2]}{k_*^2}.
\]
For \(I=kn^2l,\ V=Ikg\), a plus subscript denotes the positive
product evaluated at each field enlarged by its error. Write
\(\Delta P=P_+-P\) for these products. Variation of constants in
the metric equation and the integrated \(d\) constraint give
\[
 e_g=e^{2y^2 A_1 I_+}
       (r_0+y r_g+2y^2 A_1[g\Delta I]),\quad
 e_d=\frac{2y A_2[\Delta V]+r_d/2+d[(k+e_k)^2-k^2]}{k_*^2}.
\]
The positive differences pay exactly the expansion terms with at
least one error factor. At \(z=m=0\), use the axis cell for \(c=l(0)\).
Writing \(U=2y kgn^3+3dn\) as a positive product sum, the two charges are
\(\Delta(cd)+r_l/l_*\) and \(\Delta(cl^2U)+r_m\).

At the common radius (binary64 \(10^{-9}\)) enlarge the real part
and tangent radius separately by each computed error. A product has
tangent radius \(\|a_0\|b_1+\|b_0\|a_1\), where the subscripts 1
denote radii, and an inverse costs \(a_1/\inf(a_0)^2\).
Compute \(L,N,G,R=yK\) and
\[
 J=2A_2(K^2LGN^2)/K^3,\quad Y=A_0W/K,\quad U_0=W/L,\quad \bar g=G-RD .
\]
Away from the axis intersect \(J\) with \((D/K)/y\).
The final symmetric intervals include both dual signs. The independent
check also enforces the \(1/256\) tangent-density condition.

## Actual transported errors

The [trajectory run](dual_kernel_trajectory.py) records the two
arrays of 512-cell tube inputs at the differentiated and algebraic
calls on every slab and checks equality between the calls. It repeats
the seven estimates above there, with \(e_m=m\). The maxima of the
returned seven errors, rescaled by \(2^{14}\) on the second trajectory,
must recover the exact field file used by the comparison.

For the differentiated calls use the
[regular axis identities](../audit/signed/origins_linear.md#differentiated-constraints-and-jumps)
with \(D=272\). Let \(q=2(7D+2)^2 r_d\), \(B_0=r_d/2\).
The reference estimate for \(X\) is \(2A_2[V]+q/3\) and the error
estimate is \(2A_2[\Delta V]+q/3\). The checker evaluates the positive
products of those identities twice, at the reference and at the
enlarged inputs, then subtracts. The residual terms in \(d',yn',g'\)
and \(U'\) count once in the reference and again in the difference.
They include the \(B_0\) terms for the two polynomial derivatives.
This verifies the two differential source bounds and the coefficient
of the log-density derivative error in the scalar source.

## Derivative launch, restarts and scalar integration

The [independent trial calculation](trial_source.md) now bounds the
launch wave and its physical derivative directly, by
\(1.333\,10^{-40}\) and \(1.026\,10^{-35}\). Either calculation
supplies the allowances used for the first trajectory below.

At launch the log-density derivative error is zero. For the scalar
use the RT wave allowance \(2\cdot10^{-39}\), the upper endpoint of
the [RT third derivative](../../../plan/centre_cone/results/bondi_c2_return_cert.json)
and three exact differentiations of the rational initial wave \(P\).
At any label a one-sided three-point formula with \(h=10^{-15}\)
fits on one side and gives
\[
 \frac{4(2\cdot10^{-39})}{h}
   +h^2(\|w_*'''\|_\infty+\|P'''\|_\infty)<10^{-22}.
\]
The absolute finite-difference weights sum to \(4/h\). Taylor remainders
at \(h,2h\) give the stated cubic cost after division. On the second
trajectory add \(2^{-14}\cdot0.002\) for the stipulated initial slope
error. The interpretation of that condition is in [entry](entry.md).

Let \(Z,P_m\) bound the two derivative errors entering a slab. Use
\(b=\min l_{\rm lo}-r_{\rm tan}-j_l>0\), subtracting the density tangent
radius and full density jump from the real lower bound. Let \(a\)
bound the proposal derivative of \(l\). The local differentiated
outputs above are \(D_z,D_m,K_m\) in each cell. With the jump norms
\(j_l,j_l',j_m'\), the updates are
\[
 Z^+=Z+j_l'/b+a j_l/b^2+\max_i D_{z,i}/250,\qquad
 P_m^+=P_m+j_m'+\max_i(D_{m,i}+K_{m,i}Z^+)/250.
\]
The first jump estimate follows by subtracting the two quotients
\(l'/l\), using the common reciprocal bound. Dropping damping gives
a supremum valid throughout the slab. The scalar row therefore uses
the updated \(Z^+\), even at the last step. Convert to a density
derivative error by maximizing
\((l+e_l)Z^++e_l a/b\) over cells. The scalar error and both field
error maxima are those of the same slab.

The checker multiplies the second trajectory's final four errors by
\(2^{14}\) and compares both sets of four against the exact binary64
values of the archived [terminal rows](../../../plan/centre_cone/results/bondi_stage4_shape_dual.log).
Thus the local inequalities, derivative jumps and accumulation recover
the inputs used for the [physical slope check](entry.py). This remains
conditional on the RT launch allowances, regularity of the constrained
equations and the [transport comparison](transport_kernel.py) establishing
the two undifferentiated tubes.

## Replay

~~~sh
.venv/bin/python -B output/verification/reduced/dual_kernel.py --workers 8 --write
.venv/bin/python -B output/verification/reduced/dual_kernel_trajectory.py --workers 8 --write
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_dual_kernel.py
~~~

Run from the repository root with the [shape inputs](shape_residual.md)
available. Both scripts accept `--check` for inspection of the
saved records only. The recorded trajectory run called the capture
with six workers and the independent calculation with eight workers
using `--reuse`. This mode checks a pinned tube file under
`tmp/reduced-jacobian-kernel`.
