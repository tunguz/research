# From spatial samples to a continuous comparison

[Strip calculation](strip.py) · [Temporal calculation](temporal.py) · [Record](temporal.json)

Use the actual rising turn as time zero throughout. For the exact optical source let
\(P\) be the first 81 anchored coordinates and \(Q=I-P\). The
[spatial proof](spatial.md) encloses \(NP\) at 1,024 equally spaced knots,
including the full norm of the error beyond the 257 stored output coordinates.
We use a different temporal polynomial on each half-step. The source on high
inputs is treated [separately](high.md).

## Holomorphic surrogate

The only data here are the RT dyadics. Assume the actual real \(\nu\) in its
certified interval. We use the following two parameter families.

1. Evaluate the finite reference fields on the strip \(|\Im s|\le3/5\).
2. At real time, add to the reference fields the true correction divided by
   \(\epsilon=2^{-277}\), multiplied by complex \(\zeta\), \(|\zeta|\le\eta=10^{-3}\).
   Only real arguments of the unknown fields occur.

Write \(z=(1-x)/(1+x)\),
\(q_i=\omega_i(s-\log(1+x)/\nu,-z)\), \(c=\nu-\omega_2(s,1)\).
Define
\[
 H=1+zq_2/\nu,\quad I(z)=\int_z^1\frac{q_2(u)}{\nu(1+u)}du,
 \quad E=e^{-I},\quad J=EH,\quad
 P_g(z)=\int_0^z\frac{u q_4(u)^2}{(1+u)\nu^2 H(u)}du.
\]
Here and below the ray arguments are evaluated at the integration point.
Use \(G=(\nu/c)\exp(P_g-I(0))\) in the spatial source formulas.
For the true fields, \((\log g)_y=2yn^2\), \(y=(1-x)E\) and \(y_x=-J\)
give \(\log g=P_g\). The optical clock identity
\(c=\nu J(1)\int_0^1 Jg\,dx\), with \(J(1)=e^{-I(0)}\),
identifies this \(G\) with the normalized physical lapse.
The auxiliary formula avoids inverting a complex integral of \(g\).
No claim is made that auxiliary fields solve the field equations.
Use real coordinate formulas extended by complex multiplication throughout,
without conjugating variations.

For angular coordinate \(z=\sin\theta\) each basis element is
\(\cos(n(\pi/2+\theta))\). On each of 512 cells combine the radial coefficients
at the midpoint, and add the absolute coefficient sum weighted by
\(n\pi/(4\cdot512)\) to each of the real and imaginary errors. At positive
temporal frequency \(m/2\) the two conjugate terms together cost at most
\(2\cosh(3m/10)\) times the modulus of the radial sum. The zero frequency is
real. The real ray shift affects only the phase. Keep \(m<80,n<88\) in the
midpoint sums, add the full componentwise absolute cost for all omitted terms
and add \(\eta\) for the second family. Apply the same time estimate to the
exact positive-end trace, summing radially first.

The clock and \(H\) have positive real parts, bounded below respectively by
0.238 and 0.463. For each cell \([l,r]\) in \(z\), use the positive weights
\(d=\log((1+r)/(1+l))\) and \(r-l-d\) for the two integrals. To bound all
partial integrals sum nonnegative upper bounds on the positive and negative
parts of the real integrands separately. The code obtains
\(\Re P_g<10.43\), \(-0.898<\Re I<1.793\), \(|G|<58550\).
Also \(|G_x|\le |G|\|q_4\|_\infty^2/(\nu^2\inf\Re H)\) by differentiating
the integral.

For mixed derivatives of the fields of orders \((a,b)\), the retained and
omitted dyadics are all summed with factors
\((m/2)^a n^{2b}\cosh(3m/10)\), including the index multiplicities. This
uses Markov's inequality on the original radial variable. Add
\[
 \eta 2^{-a}\max_{m\ge0} m^a(64/65)^m\max_{n\ge0} n^{2b}(4/5)^n .
\]
Successive ratios decrease, so the integer search stops at a true maximum.
Apply the chain rule through order three with bounds \((1,1,2)/\nu\) and
\((2,4,12)\) for the derivatives of the two arguments. The remaining
nonnegative ordinary derivative bounds follow from Leibniz's formula, the
identity \(E_x=-q_2 E/((1+x)\nu)\), differentiating reciprocal products,
and \(\partial_x^j H_a=H_{a+j}\partial_x^j\) for the radial Hardy averages.
On the unit input sphere \(|f|\le\sqrt2\) and \(|f'|\le80\) by the normalized
Legendre basis. In the variation of \(\log g\), the undifferentiated integral
retains the factor \(\int_0^1(1-x)dx=1/2\).
The Euclidean norm of the final value and derivative caps bounds the anchored
norm. All operations are holomorphic on these families by the denominator
checks and integration over compact real intervals.

The resulting operator cap is \(M<1.415\cdot10^{35}\). Cauchy in \(\zeta\)
bounds the true correction on the real line by
\(D=M\epsilon/(\eta-\epsilon)<5.827\cdot10^{-46}\).
Odd factors of field 4 occur in pairs, so the reference source has period
\(2\pi\). Shifting the Fourier coefficient contour in the strip bounds each
coefficient by \(Me^{-3|j|/5}\). Consequently there exists a real operator
trigonometric polynomial \(S\) of degree \(k=194\) satisfying
\[
 \|NP-S\|_\infty\le b=D+2M e^{-3(k+1)/5}/(1-e^{-3/5}) <9.66\cdot10^{-16}.
\]
No coefficients of this polynomial have to be estimated numerically.

## From differences to derivative bounds

Let \(h=2\pi/1024\). For either projected part of \(S\) write \(V\)
for the restricted operator polynomial. Suppose the stored, truncated
matrices at the knots approximate \(V\) within \(e\), and the largest
Frobenius norm of their cyclic differences of even order \(j\) is \(d_j\).
Then
\[
 h^j\|V^{(j)}\|_\infty\le
 B_j=\frac{d_j+2^j e}{1-\tfrac12(kh)^2(1/4+j/12)} .
\]
Indeed, choose a real norming functional at the peak of the derivative.
Its scalar derivative of order \(j\) has a stationary maximum there.
Bernstein's trigonometric inequality applied twice bounds the next
second derivative by \(k^2\) times that peak. A central difference divided
by \(h^j\) averages the derivative against the sum of \(j\) independent
uniform displacements in \([-h/2,h/2]\), by the fundamental theorem of
calculus. Center at the nearest knot. The second moment about the peak
is at most \(h^2(1/4+j/12)\). Apply Taylor's inequality inside the average.
The stored difference is within \(2^j e\) in norm, since the absolute
binomial coefficients sum to \(2^j\). The code verifies the positive
denominator. This argument includes the seam.

## The two output parts

Let \(U=2^{42}\) and let \(a\) be the full packet error at the knots.
The binary64 data are decoded by integer bit fields and truncated toward
zero in units \(1/U\), including the subnormal case.

* For \(PS\) take \(e=a+b+81/U\) and \(j=6\).
  On a unit knot interval interpolate the six consecutive matrices at
  indices \(-2,-1,0,1,2,3\). The sum of absolute cardinal weights is below
  10 by bounding each numerator product by 36 and summing reciprocal
  factorial denominators. Pairing the nodes about the midpoint gives
  nodal product at most \((1/4)(9/4)(25/4)=225/64\).
  Scalar Lagrange remainder applied to norming functionals therefore gives
  error \(225B_6/(64\cdot6!)\). On each half interval, write the interpolant
  at \((i+u)/2\) in powers of \(0\le u\le1\), \(i=0,1\), and floor each
  coefficient in units \(1/U\). The resulting polynomial \(B_f\) satisfies
  \[
    \|PNP-B_f\|_\infty\le b+225B_6/(64\cdot6!)+10e+486/U
        <4.266\cdot10^{-10}.
  \]
  Distinct half-interval polynomials need only agree with this estimate
  at their endpoints.
* For \(QS\) on each band of width \(r\), use \(e=a+b+\sqrt{176r}/U\),
  \(j=2\). Linear interpolation between the **exact** projected endpoint
  values of \(S\) costs at most \(B_2/8\). The spatial knot maximum for
  the true high output thus increases by at most \(2b+B_2/8\).
  The omitted infinite-dimensional output is covered by the full spatial
  estimate at the knots and the uniform Fourier tail. Only differences
  use the truncated stored high rows.

Combine the two parts in quadrature by orthogonality. For bands
\(0\!:\!48,49\!:\!64,65\!:\!80\) the resulting full errors are bounded by
\(3.950\cdot10^{-7},1.317\cdot10^{-4},0.013718\).

All stencil weights have denominator dividing 3840. Before integer NumPy
operations the largest possible partial sum is bounded by the maximum
magnitude times the sum of the absolute weights. Differences use the
corresponding power of two. Squaring for Frobenius bounds first shifts
absolute integers down enough to keep the entire sum in signed 64-bit
range, then restores the discarded bits by a Euclidean error allowance.
The exported binary64 coefficients are checked exactly by decoding and
requiring the discarded mantissa bits to vanish. All ceiling decimals use
exact integer division of dyadic upper endpoints.
