# The optical turn and the moving physical clock

[Phase calculation](phase_source.py) · [Background result](phase_source.json) ·
[Reset calculation](phase_reset.py) · [Combined bounds](source_proof.json) ·
[Tests](../../../tests/test_reduced_source_proof.py)

There are three times here. Write \(\sigma\) for optical time,
\(s\) for physical log-radius time and \(\tau\) for incoming-label
time. The real spatial samples start at an exact binary optical phase.
The signed trial starts at the exact rising turn. Positive inputs move
the label time at which the same physical half-period is attained.

## 1. Isolating the true optical phase

Use \(\epsilon=2^{-277}\) for the scalar and weighted field
correction supplied by the [RT proof](rt_proof.md). Start from both dyadic tables in [the spatial proof](spatial_source.md).
At the axis, \(\xi=0\), so \(T_j(0)=\cos(j\pi/2)\). At the outer clock
evaluation, \(\xi=+1\), so all radial modes enter positively in the
trace formula. Write
\[
 A(u)=\omega_4(u,0),\quad B(\sigma)=\omega_2(\sigma,1),\quad
 h=\log(2)/\nu,\qquad c=\nu-B.
\]
A time derivative of an unknown correction costs at most \(64\epsilon\).
Indeed \(m(64/65)^m\le64\) by the binomial inequality and a mode has
frequency \(m/2\). The extra factor of two is harmless.

In the entire bracket \([4\arctan(3/40),4\arctan(5/64)]\) the
interval evaluation of \(A'\) is strictly negative. Put
\(\sigma_b=1244678822333071/2^{48}\).
At \(\sigma_b-h\) the corrected value is positive, and at
\(\sigma_b-h+2\,10^{-13}\) it is negative. Both points are in the
bracket. After 182 sign-resolved bisections the interval for the unique
zero \(u_*\) has radius below \(10^{-66}\). An ambiguous sign stops
the check. The true optical turn \(\phi=u_*+h\) satisfies
\[
 1.7617053554927176186\,10^{-13}
   <\phi-\sigma_b<1.7617053554927176187\,10^{-13}.
\]
The positive direction follows from the minus sign in the central scalar
velocity below. This also fixes which side of the sampled evolution
requires the short backward lift.

Since \(B\) is periodic, its mean from the reference has at most
\(\epsilon\) error. Directly compute
\(T=2\pi(\nu-\langle B\rangle),\ \rho=e^{-2\pi\nu},\
q_0=e^T\rho^2\). Check containment in the intervals used by the finite
comparison. In the anchored basis the dilation matrix has squared
Frobenius norm
\[
 \nu^2\sum_{j=0}^{79}\left((j+1)^2+(2j+1)j^2\right).
\]
The diagonal gives the first term. Squaring and summing the off-diagonal
entries uses \(\sum_{i<j}(2i+1)=j^2\). The result agrees with the
[independently assembled generator](spectral_kernel_panels.py). For
the causal phase lift we retain \(2\,10^{-13}\), source bound 259
and weight .715. Including all three continuous discrepancies gives a
factor below \(1.000000000205\).

## 2. Covering the background return

Use \(s(\sigma)=\int_\phi^\sigma c(v)\,dv\). Define
\[
 I(\sigma)=\int_0^1
 \omega_2(\sigma-\log(1+x)/\nu,(x-1)/(1+x))
 \,\frac{dx}{\nu(1+x)} .
\]
At \(x=1\) one has \(J=e^{-I}\), hence
\[
 n(s,0)=-\frac{e^I}{2\sqrt2\nu} A(\sigma-h),\qquad
 \partial_s n(s,0)=-\frac{e^I}{2\sqrt2\nu c}
 [A'(\sigma-h)+I'A(\sigma-h)] .
\]
To recover the **finite** time polynomial in \(I\), use the 1,024
enclosures before spatial truncation. For \(w_j=\int_0^1T_j(2x-1)/(1+x)\,dx\),
the Chebyshev recurrence gives
\[
 w_0=\log2,\quad w_1=2-3\log2,\quad
 w_{j+1}=4m_j-6w_j-w_{j-1},\qquad m_j=\int_0^1T_j(2x-1)\,dx .
\]
Use 1,536 bits for this unstable recurrence and enclose the resulting
weights individually in dyadic intervals. Pay the radial value errors
in the integral and allow one more correction of \(h\epsilon\) to
enclose the finite field. This field has time degree at most 224 for
the fixed true \(\nu\). The DFT therefore recovers all of its coefficients
without aliasing. Differentiate this polynomial and add the separate
true-field corrections \(h\epsilon\) and \(64h\epsilon\) to value and
derivative.

On each of 16,384 closed optical cells use midpoint Fourier values
plus the derivative coefficient sum times half the cell width. For
the odd modes restore the half-frequency after the DFT. Integrate the
even cone modes exactly at the edges with an additional \(2\pi\epsilon\)
clock allowance. The clock stays above .24709. Check every cell
whose time enclosure could intersect each prescribed closed window.
The exact half-odd symmetry gives \(n(s+T,0)=-n(s,0)\), extending
the initial segment through the right arrival edge.

| Background quantity | Verified lower | Required lower |
|---|---:|---:|
| \(\partial_s n\) on \([0,.08]\) | 15.592 | 15.006019 |
| \(n\) on \([.08,T-.08]\) | 1.404 | 1.318243 |
| \(-\partial_s n\) on \([T-.08,T+.08]\) | 15.592 | 15.006019 |
| \(n(T-.08,0)\) | 1.441 | 1.341129 |
| \(-n(T+.08,0)\) | 1.404 | 1.318243 |

These prove the RT sign and transversality estimates. Uniform control of
perturbed \(C^1,C^2\) solutions during first return remains a separate
[local comparison](local.md).

## 3. Moving the small positive return

This part is conditional on the [signed transport](kernels.md) and
the [matched variation](trial_source.md) after the dominant line is known.
Let \(E=\int_0^1 L\,d\eta,\ C=L(0)\) on the last slab.
The [label equations](../../../plan/centre_cone/bondi_stage4_ray_labels.md)
give \(s=\tau-\log E\). The unperturbed cut has
\(\tau_*=-\log(1-Y(\rho))=0.51314013826\ldots\) with
\(E_0(\tau_*)=\exp(\tau_*-T)\). Check agreement of this number with
the independently integrated density. The five time-polynomial
proposals at amplitudes \(k2^{-27}\) give the five coefficients of
\(E\) by exact Chebyshev integration and rational Vandermonde inversion.

An integrated identity avoids a spatial derivative estimate here.
Since \(L_\tau=(1-\eta)L_\eta-CLd\),
\[
 E_0'=E_0-C-\int_0^1 CLd\,d\eta .
\]
The zero proposal satisfies the same identity with additive defect
bounded by the seventh [shape residual](shape_residual.md). Write \(l,d_*\)
for absolute coefficient sums of the proposed density and field \(d\),
and \(e_l,e_d\) for their [trajectory errors](dual_kernel.md). The
derivative of the proposed mean differs from the true derivative by at most
\[
 2e_l+(l+e_l)^2(d_*+e_d)-l^2d_*+\mathrm{defect}
 < 2.651\,10^{-27}.
\]
Thus we can differentiate the nominal polynomial and explicitly account
for the derivative error. This yields \(s_0'=1-E_0'/E_0>3.31511\).

Use \(K\ge1,\ Kr\le b=6\,10^{-6}\) and the input allowance \(.02K\)
in [the small return](../../../plan/centre_cone/bondi_stage4_shape_transport.md#small-input-return-and-restart).
For the corrected density surrogate the first coefficient is the matched
variation and the constant term is exact. Use the allowance \(2\,10^{-6}\)
on the first coefficient, covering the terminal density comparison. Put
\(\Delta=E_1+r(E_2+r(E_3+rE_4))\). The cellwise sup bound
\(Z=\max(F_L+.02A_L)<.607728\) on the final slab comes from the two
propagated log-density envelopes. The three arrays, including the dual
errors, must have the digests of the actual transport outputs.
Positivity implies the same multiplicative interval after integration.
The log of the mean therefore has error at most \(Kr^2Z\).

For any test time in \([.513135,.513141]\), the mean value theorem gives
\[
 \frac{\log E_r-\log E_0}{r}
 \in\frac{\Delta}{E_0+[0,b]\Delta}+[-bZ,bZ].
\]
The bound also applies in the limit at zero. Divide by the range of
\(s_0'\) on the entire time interval. The two intermediate times can
be different, so the checker takes independent hulls over 64 closed
cells before dividing. This gives
\[
 -.795493<(\tau_r-\tau_*)/r<-.795414,\qquad
 .513135365<\tau_r<.513140139.
\]
Indeed the entire interval \(\tau_*+r\,\mathrm{rate}\) lies strictly
inside the window. Equivalently \(s_r-T\) has opposite signs at its endpoints.
The positive physical clock gives the unique crossing. The narrower
rate interval fits the original broad signed-section comparison.
The physical wave estimate on that section and the later finite-amplitude
transport have their own proofs. This scalar calculation supplies the
clock component only.
