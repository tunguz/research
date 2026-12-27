# The critical edge, launch clock and tapered initial cone

Recompute both records from the repository root with

```
.venv/bin/python -B review/escape-independent/boundary/field.py --workers 4
.venv/bin/python -B review/escape-independent/boundary/edge.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/escape-independent/boundary
```

Use `--write` on each script in that order to replace its JSON.
The calculation uses the independently reconstructed
[phase](../../trial-independent/phase.md), [Stage 3 chart](../../retention-independent),
the RT dyadic table, the refined mode and the dyadic periodic polynomial.
The latter is a proposal whose interior equations are checked in
[exterior](../exterior/README.md). The hypotheses include the RT
weighted correction \(2^{-277}\), chart and gauge identities, and the
specified smooth family. Gauge and spacetime arguments remain analytic.

## Common physical bounds

`field.py` requests 1536 phase cells and 640 radial cells in the Stage 3
interval chart. Half-period parity suffices for absolute bounds. On each
closed cell it evaluates the physical derivatives through third radial
order, the metric and its first derivative including the regular
axis quotient, and
\[
 f_s=(b-r)f_r+(2b'-1)f+2rn^3G-3b'n,\qquad 2r(1-r)f_r .
\]
The latter two absolute bounds are 168 and 134. The chart derivative
has reciprocal below 3. The diameter argument below for crossing time
uses this same inverse bound.

## Continuous edge and trial comparison

In `face.py`, \(b,c\) denote the two endpoint traces of RT field 2,
and \(v\) the negative endpoint of field 4. The physical clock advances
at \(\nu-b\) in optical time \(t\), with increment \(T\) per \(2\pi\).
The pullback on a ray uses \(\xi=(x-1)/(x+1)\) and time
\(\phi+t-\log(1+x)/\nu\). Endpoint derivatives use
\(T_j'(-1)=(-1)^{j-1}j^2\) and
\(T_j''(-1)=(-1)^j j^2(j^2-1)/3\).
At \(x=0\) set \(J=(\nu+c)/\nu\) and
\(J_x=(c_x-c)/\nu+1-J^2\). The physical-edge equations give
\[
 q=-v/[\sqrt2(\nu+c)],\qquad
 Q=2q+[v_x-v(1+J_x/J)]/[\sqrt2(\nu+c)J],
 \qquad k=-(b+c_t/(\nu+c))/(\nu-b),\qquad a=1.
\]
All quantities use the true rising phase. The clock itself is integrated
mode by mode with a correction allowance \(7\cdot2^{-277}\)
over a half-cycle.

To bound the mismatch continuously, compose the proposed face directly
with this forward clock. Its difference from each true edge value is
\(4\pi\)-periodic, with the appropriate sign across \(2\pi\).
The weighted RT estimate controls the strip \(|\Im t|\le a_0=1/40\).
An endpoint derivative costs at most
\(\sum j^2(4/5)^j=180\) and a time derivative costs
\(w/[2(1-w)^2]\) with \(w=e^{a_0/2}64/65\). Subtract the nonconstant
masses from the two real constant terms to bound both denominators
away from zero. The imaginary clock displacement is bounded by
\(a_0\sup|\nu-b|\) on the strip. These estimates yield strip
bounds \(B\) for the four differences, recorded under `face.strip`.

Cut the Fourier series after index \(h=4600\) in frequency units
\(1/2\). Contour shift bounds the omitted series by
\[
 R=2B e^{-a_0(h+1)/2}/(1-e^{-a_0/2}).
\]
At the maximum modulus of the real truncated polynomial its first
derivative vanishes. The trigonometric Bernstein inequality bounds
its second derivative by \((h/2)^2\) times its supremum. Every phase
lies within \(\pi/N\) of a sample including sign reversal, with
\(N=32768\) per half. Thus for a certified grid maximum \(G\)
the continuous mismatch is at most
\((G+R)/(1-(h\pi/(2N))^2/2)+R\). This is below
\(2\cdot10^{-14}\) in each field. The second-grid test uses 49152
samples and index 5100.

Enlarge each physical trial value by this error and by the clock gap
times its first absolute temporal moment. Add the prelaunch tolerances
\((1.7\cdot10^{-7},8.5\cdot10^{-8},1.1\cdot10^{-6})\) in \(Q,q,k\).
Check **every** closed metric strip touched, including both sides at a
seam. In this domain \(.26958<k<.50332\). Applying these statements to
the nonlinear solution requires an independent bound for its distance
from the RT edge. Later negative times require their own strip checks.

## Ray time and taper

For the backward foot \(\rho=e^{-2\pi\nu}\), put
\(d=\log(1+\rho), h=d/\nu\). Integrate field 2 along
\((\phi-ht,1-2e^{-dt})\), \(0\le t\le1\), multiplying by \(h\).
A 520-point Gauss rule applies to the retained modes. The ellipse
of parameter 1.03 on the unit interval stays within the weighted RT
domain by the two inequalities in `ray_time`. Both field masses
are below 6. The Chebyshev tail from order \(2N\) costs
\(12(1.03)^{-2N}/(1-1/1.03)\), paid twice for exact and quadrature
integrals by positive weights and polynomial exactness. Omitted modes
and the RT correction are added in real absolute norm to obtain the
integral \(I\). The true crossing
\(-\log[1-(1-\rho)e^{-I}]\) lies between .513137 and .513141.
A further .4 optical units give a ray time beyond .516 with radius
clock below 2, using the chart derivative and clock speed bounds.

For the collar, Cauchy estimates on disks of radius \(10^{-4}\)
over \([-10^{-12},0]\) control endpoint derivative errors and
variation through third order. The derivative \(J\) is above 3.
Implicit differentiation in physical radius gives
\(f=2n+rn_r, f_r=3n_r+rn_{rr}\), and
\(|f_{rr}|<10^{34}\). For the refined mode form the exact integer
Chebyshev coefficients of \((2+r\partial_r)N_1\).
Beyond 1 up to \(1+2c\), \(c=10^{-50}\), the polynomial growth costs
at most \(e^{192\sqrt{8c}}\). The two gauge subtractions use the
recomputed axis jets.

The remaining scalar estimates follow
[window taper §§1–3](../../../output/verification/reduced/window_taper.md).
Retain the cancellation \(|7f(1)/2+f_r(1)|<.01821\) before adding
perturbations. This bounds the log derivative of \(r^{7/2}(f+pZ)\)
by .019 on the join, and the initial divided difference by .0077.
Integrating \((rq)'=Q\) and using \(y=1/r\) to integrate the tail
mass gives \(|C_p|<.035, M_B(0)<.1522\) on \(|p|\le4\cdot10^{-90}\).
The critical curvature coefficient exceeds 7.88 by the recomputed
axis window. The upper duration coefficient is
\(3.02\exp(3.02 M_B(0))/.755<6.34\), conditional on the exterior
comparison and continuation on all finite prefixes as in
[the causal argument](../../../output/verification/reduced/causal_proof.md).
