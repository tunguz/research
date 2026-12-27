# From integer proposals to the signed comparison

[Reconstruction](range_kernel.py) · [Native checker](range_kernel.cpp) · [Report](range_kernel.json) · [Controls](../../../tests/test_reduced_range_kernel.py)

The checker takes the 6,856 charts of the [polynomial proof](ray_residual.md).
Every raw integer proposal is reopened, with the ordered node digest from the
pinned ledger. Chart restriction is independently identified by the rational
cardinal transform in [signed transfer](signed_transfer.py). The 288 streams
comprise the scaled cut, 47 prefixes and 240 suffixes. The comparison includes
the first and last subintervals of each time slab and every closed radial cell.

## A direct scalar enclosure

Let the phase and time coordinates be in \([-1,1]\), the radial coordinate
\(x=2y-1\), and consider one of seven fields. A coefficient in the restricted
phase power basis is \(v_{akj}=\sum_h P_{ah}c_{hkj}\) with \(a,h\le8\),
\(k\le16,\ j\le192\). Here \(c\) is the file integer times \(2^{-104}\).
With \(B_{akj}=\sum_h |P_{ah}c_{hkj}|\), the absolute mass is
\(M=\sum_{akj} B_{akj}\). Cancellation in \(v\) is important.

At each time and radial vertex, compute the nine coefficients of the phase
polynomial by Horner evaluation in time and a direct Chebyshev sum. Take the
zeroth value plus and minus the absolute sum of the last eight. For fixed
phase, interpolation between time and radius vertices has error at most
\[
 C=\sum |v_{akj}|\left(\frac{k(k-1)}{2s^2}
                +\frac{j^2(j^2-1)}{6n^2}\right).
\]
Indeed the coordinate widths are \(2/s,2/n\), and the chord error is at
most the second derivative bound times width squared over eight. For
Chebyshev the second derivative has supremum \(j^2(j^2-1)/3\), by the
nonnegative Chebyshev expansion of successive derivatives. Each linear
interpolation is an averaging operator of norm one, so the errors add.
Taking the hull of the four padded vertices works for all three variables
simultaneously. The computed interval must fit inside the production box.

### Rounding budget

The native routine uses binary64 nearest rounding for this part, with
gradual underflow, no contraction or reassociation and a final check for
invalid, overflow and division by zero. Take \(u=2^{-53}\) and
\(\gamma_m=mu/(1-mu)\). In a chain of at most \(m\) rounded operations
each term is multiplied by a product of perturbations whose distance
from one is at most \(\gamma_m\). Absolute masses pay for signed sums.
The budget uses the following bounds.

* File integers fit in 150 bits in the underlying transport. Assume the
  Python to binary64 conversion has relative error at most \(4u\).
  Scaling by the indicated power of two is exact. Each transform entry
  has rationally verified relative error at most \(2^{-48}\), so exact
  zeros remain zero. Magnitudes are bounded by \(2^{18}\) for the matrix
  and \(2^{46}\) for the scaled coefficients. The nine products and
  additions contribute at most \(\gamma_{18}\) times the corresponding
  perturbed mass. Thus the computed \(v\) is within \(2^{-45}\widehat B\)
  of its true value, apart from absolute underflow charges. The native
  curvature sum uses \(|\widehat v|+2^{-40}\widehat B\).
* The powers defining the curvature weights are small integers. The
  weights use fewer than ten rounded operations. There are
  \(9\cdot17\cdot193=29529\) nonnegative terms. Including final additions
  and the roundings in forming interval endpoints, the relative loss on
  the curvature part is bounded by \(\gamma_{30000}<3.34\,10^{-12}\).
  The multiplier \(1+2^{-35}\) absorbs this loss. The computed mass is
  at least \((1-2^{-37})M\) up to the absolute charge.
* The integer Chebyshev recurrence at each radial vertex keeps denominator
  \(n^j\) and checks that the dyadic basis value is within \(2^{-52}\)
  absolute and has magnitude at most one. Time vertices are exact dyadics.
  After restriction the path from a coefficient to a vertex has at most
  34 time operations, 386 radial operations and 16 phase and final
  additions. The restriction, basis and evaluation errors, including
  endpoint rounding on the mass part, total less than \(2^{-40}M\).
  The actual pad uses \(2^{-32}\widehat M\), leaving room for rounding
  this pad as well.
* For clarity, one can add \(2^{-1074}\) absolute at each elementary
  rounding. Per field and output, even counting all vertices, there are
  fewer than \(2^{32}\) operations. A single such error has total
  amplification below \(2^{50}\). After restriction all evaluation
  factors have magnitude at most one apart from curvature weights below
  \(2^{12}\), sign changes and absolute values are nonexpansive, and
  even a restriction error reused across all vertices has fewer than
  \(2^{15}\) copies per path through the mass, curvature and vertex sums.
  Input conversion is normal or zero. The additive pad \(2^{-940}\)
  covers these absolute losses even after the last rounding.

These deliberately generous constants require only the scalar evaluation
order of the checker. The production contractions may use a different order.

## Radial equations, strip radius and sources

The second part uses upward rounding with negation for lower endpoints in
[the interval primitives](../audit/annulus/boxes.hpp). Every positive
reciprocal requires a positive lower endpoint. For the exponential at
\(z\), require \(|z|\le8\), evaluate through degree 18 at \(z/8\),
widen by \(2^{-55}>3/19!\), and square the interval three times. The
radial mean \(A_j f=\int_0^1 t^j f(ty)\,dt\) is monotone on a cell for
each piecewise constant endpoint function. Indeed it equals a constant
plus a multiple of \(y^{-j-1}\) there. Its value at the axis is the
first endpoint divided by \(j+1\). At edge \(i/n\), integrate the first
\(i\) cells with weights
\[
  \frac{(h+1)^{j+1}-h^{j+1}}{(j+1)i^{j+1}},\qquad 0\le h<i.
\]
Powers through three are exact small integers. Both adjacent edge values
enter every cell.

Write \(l,m,w,k,u,g,d\) for the seven proposal fields, with \(u\) the
proposal for \(N\). The first five prices bound the integrated defects
described in [the polynomial proof](ray_residual.md). All are below
the selected common \(\delta\). For a trial with
\(|\log L-\log l|,|M-m|\le r\), use
\[
 L=l e^{[-r,r]},\quad K\in(k+[-\delta,\delta])e^{[-r,r]},
 \quad W=(m+[-r,r])/L
\]
in interval notation. The second inclusion uses \(K=A_0 L\).
Writing \(e_v\) for an absolute difference, compute
\[
 e_L=|l|(e^r-1),\quad e_K=|k|(e^r-1)+\delta e^r,\quad
 e_W=(r+\delta+|w|e_L)/L_{\min},
\quad
 e_N=\frac{A_1(K e_W+|w|e_K)+|u(k+K)|e_K+\delta}{K_{\min}^2}.
\]
Here and below positive right sides are upper bounds. To compare the
lapse exponent use
\[
 b=2y^2 A_1(K N^2 e_L+l N^2 e_K+lk|N+u|e_N).
\]
The primitive error in \(g\) gives \(|g-g_*|\le\delta g_*\) for
\(g_*=\exp(2y^2 A_1(ku^2l))\), by the positive resolvent in
[signed transfer](signed_transfer.md). Hence the true lapse lies in
\(G\in g\,e^{[-b,b]}/[1-\delta,1+\delta]\). The difference uses the
same multiplicative interval minus one. For \(D\) use the analogous
product difference of \(K^2GN^2 L\) in the \(2yA_2\) formula, then pay
\(|d(K+k)|e_K+\delta\) before division by \(K^2\). Intersect the
integrated \(J=2A_2(K^2GN^2L)/K^3\) with \(D/(yK)\) off the axis.
Check inclusion for all eight [Jacobian inputs](jacobian_kernel.md).
Here the signed segment and the forcing are centered on the **same**
polynomial. The separate early small-return comparison has its own
[center allowances](shape_kernel.md).

For the additive forcing, reconstruct \(K,N,G,D\) directly from \(l,m\)
at zero displacement. Use each individual defect instead of the common
cap. Pay the exponent difference using the larger exponential and the
primitive defect using \(g_*\). In the scalar source the signed slope for
the difference \(N-u\) is
\[
 2yKG(N^2+Nu+u^2)-3D .
\]
The remaining terms are bounded by \(2y |u|^3(G e_K+k e_G)+3|u|e_D\).
Multiply the resulting bound by \(l(0)l^2\) and add the scalar evolution
price. The log-density source is bounded by \(l(0)e_D\) plus the density
evolution price divided by \(l\). This is exactly the comparison in
the native routine. The first three cut slabs use the separate divided
prices of [the launch calculation](ray_start.py). Two cut columns are
tested throughout, with a zero third forcing. Every retry is checked
against the same forcing. The final join compares ordered input, forcing
and constrained field digests against the live [transport](transport_kernel.py).

## Quadratic forcing at the earlier small return

[The high-precision check](forcing_kernel.py) starts with the five raw
shape nodes, authenticated higher-order prices and the two propagated
tangent error columns. For each field let \(p\) be the polynomial of
absolute Laurent masses and \(q=p+e_0+e_1 t\). Form both product
majorants in exact rational arithmetic and evaluate just degrees two
and higher of their difference at \(T=6\,10^{-6}\). Together with
the higher-order price times \(T^2\) these are the eight error inputs.
The extra field radius is \(q(T)-p(0)\).

Independently, the zero-node time coefficients at all 1024 radial
midpoints are evaluated by an integer matrix with basis lattice \(2^{-70}\).
For a cell with \(|x|\le X\) and half-width \(1/1024\), the variation
of mode \(j\) is bounded by
\(\min(2,j^2/1024,cj/1024)\).
Use \(c=2,3,5,9\) respectively up to \(X=3/4,7/8,31/32,127/128\)
from the bound \(j/\sqrt{1-X^2}\) and otherwise \(c=272\). The
absolute sum of time powers of positive order pays for the entire slab.

At zero displacement take all norm bounds and add the errors to get a
second set of norms. The error of a positive product is the difference
of the two products. Evaluating that difference with 256-bit Arb avoids
the proposal's pair arithmetic. For example, with \(K=k+e_k\),
\(P=n+e_n\), the exponent integrand error is \(KP^2l-kn^2l\).
The derivative and axis lapse prices here are separate. Use the full
positive exponential times their sum and the integrated product error.
The same subtraction for \(K^2 G P^2 l\) controls the radial constraint.
For the absolute cubic majorant subtract the two values of
\(2yKG P^3+3DP\). Divide both forcing bounds by \(T^2\) and compare
all 264,192 entries, also checking the density restart, scalar jump and
displacement. Ordered repetition eight times per slab gives the exact
forcing stream consumed by the integer verifier. The denominator and
gap estimates depend on the [dual comparison](dual_kernel.md).
