# Polynomial field enclosures

[Native calculation](range.cpp) · [Exact controls](test_range.py)

The inputs are nine **untrusted** approximate solutions, each with seven
integer coefficient arrays divided by \(2^{104}\). There is no field
range input. The reader expects a validated chart in increasing local
phase order. Each row is an ordinary shifted Chebyshev expansion, with
one row per increasing time power. The comparison with the actual
constrained solution is a subsequent step.

For phase tile \(p/d\le\omega\le(p+1)/d\), write
\(v=2d\omega-2p-1\). The local cardinal basis polynomial for node \(h\) is
\[
 \sum_a m_{ah}v^a=
 \prod_{j\ne h}\frac{4(2p+1)-dj+4v}{d(h-j)} .
\]
With \(0\le p<d\le4096\) the absolute coefficient sum at each step is
at most \((8d+4)^8<2^{121}\) and the denominator is below \(2^{113}\),
within signed 128-bit arithmetic. Each \(m_{ah}\) uses a single final
division after converting the two integers. Define
\(b_{akj}=\sum_h m_{ah}c_{hkj}\) for scaled input \(c\), and let
\(M=\sum_{akhj}|m_{ah}c_{hkj}|\).

On the grid of \(s\) time intervals and \(n\) radial intervals use
the vertex values of all nine node fields. Evaluate the time dependence
by Horner, multiply by \(T_j\), and sum in radius. Apply the cardinal
matrix to each vertex. Consequently the phase value at a vertex is in the
constant term plus or minus the sum of the eight other absolute values.
The implementation caches these original node vertices by comparing all
nine raw byte strings and both grid sizes. It always recomputes the local
cardinal matrix, phase combinations and curvature.

A bilinear interpolant in time and radius lies in the hull of the four
vertex ranges. Its error on each cell is bounded by
\[
 C=\sum_{akj}|b_{akj}|\left(\frac{k(k-1)}{2s^2}
        +\frac{j^2(j^2-1)}{6n^2}\right).
\]
Indeed each one-dimensional chord error costs at most the supremum
of the second derivative times the squared width divided by eight,
and each chord operator has norm one. The second derivative norm of
\(T_j\) is its value at 1 by nonnegativity in the Chebyshev basis,
and differentiation of the Chebyshev equation at 1 gives the factor
in this formula. The coordinate widths are \(2/s\) and \(2/n\).

## Rounding

The compiler must honor IEEE binary64 and disabled reassociation and
contraction. Build with clang++ in C++20 mode, optimization level 3,
`-ffp-contract=off -frounding-math`. At the exactly dyadic vertices
the [interval primitives](../trapping/interval.hpp) under upward
rounding evaluate
\(T_j=2T_{\lfloor j/2\rfloor}T_{\lceil j/2\rceil}-T_{j\bmod 2}\)
for \(2\le j\le192\). Intersect with \([-1,1]\), check width at most
\(2^{-34}\), and use the lower endpoint. The rest uses round-to-nearest
with gradual underflow. The routine checks the rounding mode and rejects
invalid, overflow or zero-divide exceptions. The inclusion claim applies
to the caller's finite integer chart and these compilation assumptions.

Here \(u=2^{-53}\). A path of \(m\) ordinary roundings costs
\(\gamma_m=mu/(1-mu)\) in relative error against the sum of absolute
contributions, by expanding products of factors \(1+\delta\) with
\(|\delta|\le u\). Decimal conversion uses at most 92 multiply/add
operations, scaling by \(2^{-104}\) is exact, and the cardinal entries
cost at most three roundings. This gives the following estimates.

* A signed restricted coefficient incurs at most \(\gamma_{113}\)
  times its unsigned mass including its nine multiplications and
  additions. The nonnegative calculated total \(\widehat M\) differs
  from \(M\) by at most \(\gamma_{3500} M\). The total is computed
  before applying any vertex-related truncation.
* The weight in \(C\) is below 1000 for the accepted grids. Its
  numerator and denominator integers are exactly representable.
  Summing over phase before the weighted sum over the 3,281 pairs
  costs fewer than 3,400 roundings, including the weights. Therefore
  \[
  C\le (1+2^{-38})\widehat C + 1000\gamma_{113} M
  \]
  up to the subnormal allowance below.
* The vertex phase enclosure, including its absolute value sum,
  has loss at most
  \((2^{-34}+\gamma_{600})M\). A contribution passes through at
  most 34 Horner roundings, a product and at most 193 radial
  additions, the cardinal transform and the phase sum, besides
  the input conversions. The exact and stored basis magnitudes
  are both at most one.

The actual addition to each vertex radius is
\((1+2^{-34})\widehat C+2^{-32}\widehat M+2^{-920}\).
The spare margins absorb the remaining fewer than 16 roundings in
the pad, sum and endpoints, even charging \(16u/(1-16u)\) on each
of the nonnegative total and curvature and twice the vertex mass.
For gradual underflow, charge \(2^{-1074}\) absolute per operation.
For one output the evaluation uses fewer than \(2^{34}\) operations.
An additive error before restriction has subsequent total amplification
below \(2^{60}\). Indeed the sum of all absolute cardinal coefficients is
bounded by \(9\cdot12^8\), the curvature weight by 1000, and evaluation
at one vertex has time and radial weights at most one. Even charging
\(2^{15}\) additional copies covers the finite sums and reuse across
the four vertices. Integer decimal parsing and cardinal conversion
cannot underflow. Hence the absolute pad more than covers this loss.

## Single-amplitude variant

[The local comparison](local.py) specializes this calculation to a
single node with cardinal multiplier one. It uses up to 24 time powers,
273 radial coefficients, 76 integer digits, divisor \(2^{164}\), 1024
radial cells and a mass pad \(2^{-31}\). The same dyadic basis and
width test apply. The coefficient count is at most 6552 and each
curvature weight is below 1200, even with one time cell.
The previous estimates hold with \(\gamma_{180}\) for input error,
\(\gamma_{7000}\) for each accumulated mass or curvature sum, and
\(\gamma_{700}\) in the vertex estimate. Indeed the input has at most
152 roundings, a vertex then needs at most 48 Horner roundings,
one basis product and 273 additions, with no phase summation.
The numerical margins follow from
\[
 \gamma_{7000}<2^{-38},\qquad
 2^{-34}+\gamma_{700}+1200\gamma_{180}<2^{-33}.
\]
There is no amplification by a phase transform, so the same absolute
subnormal pad suffices. The extra growth applied after the range
calculation is a separate directed operation.

## Checks

The tests independently invert the rational Vandermonde matrix and
form the integer Chebyshev recurrence with denominator \(n^j\).
They compute the exact padded-free hull plus curvature, and check
both sides of each native interval. On 42 selected real boxes at
the first, interior and last radial cells of a raw clock chart, the
largest extra extension per endpoint as a fraction of the exact width
was below .000033 at \(512\times4\) and .000388 at \(1024\times8\).
The tests also exercise degree 192, time degree 16, a phase tile
with denominator 4096, replacement of the cache, zero fields and
invalid inputs. These controls are separate from the analytic
rounding estimate.
