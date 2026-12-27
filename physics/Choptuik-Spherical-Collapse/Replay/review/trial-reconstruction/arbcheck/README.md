# Stage 2A differential controls for Arb

**PASS_FINITE_ARB_CONTROLS** records 100,525 successful inclusions at
each of 384, 416 and 448 bits, or 301,575 in total. The [receipt](certificate.json)
is a separate audit of arithmetic used in [the optical chart](../../trial-independent/chart.md)
and [phase construction](../../trial-independent/phase.md). The proof of the
trial bound can be checked independently of this audit.

Start in the repository root with the two defining inputs installed. The
tested environment uses python-flint 0.9.0 with FLINT 3.6.0.

~~~sh
.venv/bin/python -B review/trial-reconstruction/arbcheck/build.py \
  --out tmp/trial-reconstruction/arbcheck
cmp tmp/trial-reconstruction/arbcheck/certificate.json \
    review/trial-reconstruction/arbcheck/certificate.json
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/trial-reconstruction/arbcheck
~~~

The [driver](build.py) reads the compressed RT coefficient table and the
degree-192 profile, checks both identities and recomputes from those inputs.
It reads neither saved comparisons nor outputs of earlier solvers.
It records source hashes, library versions and a SHA-256 digest of all
ordered comparison targets. Each record in that digest consists of the
label and two exact rational endpoints, separated by single spaces, followed
by a newline. All three passes must have identical targets and counts.
Different library versions will change the receipt even if they pass.

## What is checked

The [comparison code](differential.py) extracts the exact dyadic midpoint
and stored radius from every challenged real ball. Python integer arithmetic
on the corresponding fractions must give
\[
       m-r \le L\le U\le m+r
\]
for the reference interval \([L,U]\). Nonfinite answers are rejected.
A separate rejection rule for unexpectedly wide answers is
\[
  2r > 64(U-L) + 2^{104-p}\max(1,|L|,|U|),
\]
with \(p\) the working precision in bits. This rule ensures that a grossly
inflated ball cannot pass as a useful point answer. Only the first test
establishes containment.

For addition, subtraction, signed scalar multiplication, products and
division away from zero, endpoint extrema are exact rational calculations.
They include the negative factor \(-2\), intervals straddling zero and
both scalar operand orders. A signed \(36\times36\) interval matrix product
and a convolution of two length-257 interval polynomials are checked
entry by entry. Four corners suffice for each summand. For a fixed entry
or coefficient, each input variable belongs to just one summand, so the
sum of minima and the sum of maxima give sharp bounds for independent
input boxes. The tests include deliberate undercharging of a negative
product, an incorrect sign, a conjugated Fourier output, excess width,
a nonfinite output and malformed inputs.

### Transcendental references

The [integer oracle](integer_oracle.py) uses \(S=2^{800}\) and stores
integer endpoints in units of \(1/S\). Products use four corners, floor
and ceiling. A positive reciprocal uses reversed endpoints and outward
integer division. The square root uses the floor and ceiling of the integer
square root after multiplying a grid endpoint by \(S\).

* Machin's identity with arctangents of \(1/5\) and \(1/239\) gives \(\pi\).
  Each alternating series stops once the first omitted term is below one
  grid unit. The coefficients 16 and \(-4\) multiply the full intervals.
* Divide the argument of the real or imaginary exponential by powers of
  two until its magnitude is at most \(1/2\). The degree-136 Horner sum
  has tail at most \(2/(2^{137}137!)<1/S\) by the ratio bound. Add one
  unit on either side of each affected coordinate, then square back in
  interval arithmetic. This covers the real exponential and both
  coordinates of \(e^{it}\). For very small exact dyadics the scalar
  tests instead use exact degree-three fractions with tail bounded by
  \(2|t|^4\).
* On \([1/2,2]\), expand \(\log y=2\operatorname{atanh}((y-1)/(y+1))\)
  through odd degree 539. Since the transformed variable is at most
  \(1/3\) in modulus, the geometric tail is bounded by
  \((9/4)3^{-541}<1/S\). The code checks the degree inequalities.
* Complex multiplication encloses all consecutive powers by induction.
  For grid angles \(j\pi/N\), generate one quadrant, substitute exact
  rational components at multiples of \(\pi/6\) when present, and rotate
  by right angles. The trigonometric scalar tests with nonzero radius
  include both endpoints and every stationary value. Any quarter turn
  \(j\pi/2\in[a,b]\) must satisfy \(|j|\le 2\max(|a|,|b|)/3\)
  because the oracle certifies \(\pi>3\). Test every such integer and
  reject an ambiguous boundary comparison. At odd indices include
  \((-1)^{(j-1)/2}\) for sine. At even indices include \((-1)^{j/2}\)
  for cosine. Between consecutive quarter turns both functions are
  monotone. A negative control encloses both endpoint values of sine
  on \([0,2]\) while missing its maximum.

### Full radial sums at nine probes

The [input reader](raw_cases.py) checks the RT dimensions, scale and
frequency parities. For field 4 at the axis, \(T_j(0)\) cycles through
\(1,0,-1,0\), allowing exact radial contraction. On \([1/4,3/8]\) the
code checks opposing signs and makes 96 sign-resolved bisections of this
finite trace. The chosen midpoint \(u\) is a reproducible near-zero probe.
The comparison requires neither uniqueness of the zero nor coincidence
with the corrected launch phase.

For \(x=0,1/8,\ldots,1\) and \(\xi=(x-1)/(x+1)=a/d\), set
\[
  P_0=1,\qquad P_1=a,\qquad P_{j+1}=2aP_j-d^2P_{j-1}.
\]
Thus \(P_j=d^jT_j(a/d)\), and multiplying by \(d^{1349-j}\) gives a
common denominator. All radial summations include all 1,350 coefficients
per component, with factor 2 off the constant mode. The challenged code
uses balanced Chebyshev doubling and an Arb matrix product. Every one of
the 12,150 basis values and 8,100 contracted real and imaginary components
is compared against the direct rational result.

At \(t=u+\log(2/(1+x))/\nu_0\) the oracle generates powers of \(e^{it/2}\).
The challenged code evaluates each sine and cosine separately. For each
field sum the comparison includes the Fourier multiplicity and the sign
in \(a_m\cos(mt/2)-b_m\sin(mt/2)\). There are 4,050 sine, 4,050 cosine
and 18 full field comparisons at each precision. The suite also challenges
the nominal clock, \(\rho\), and all 450 temporal and 1,350 radial powers
of the two ellipse factors at \(R=13/10,201/200\).

### Transform and function arithmetic

* For \(N=768,1024\), place the trial coefficients \(a_j\) symmetrically
  in a length-\(2N\) array with bin zero doubled. Each forward DFT result
  must enclose \(2\sum a_j\cos(jk\pi/N)\) computed by integer dot products,
  with imaginary part containing zero. Transforming the real outputs
  again and dividing by \(2N\) must enclose every original bin by Fourier
  orthogonality and evenness. A single nonzero input \(-2+3i\) at index
  one independently fixes the transform direction. The tests also
  check the normalized DCT-II matrix of size 96 and the 16,385-point
  cosine grid.
* To exercise a full Laurent product with populated extremes, two
  symmetric length-2,049 vectors repeat and permute the signed raw
  profile coefficients. For integer entries \(u_i,v_i\), shift all
  by a common \(A\) exceeding their magnitudes. Pack into integer digits
  with radix greater than \(2049(2A)^2\), multiply, and read out the
  unsigned convolution without carries. Subtract
  \(A\sum_{i+j=k}(u_i+v_j+A)\) from digit \(k\). After dyadic rescaling
  this tests all 4,097 product coefficients, including both tails.
  The polynomial integral and derivative are also compared coefficient
  by coefficient.
* For the actual profile, test the squared norm with the anchor at zero
  and the profile itself as the integrand before squaring. The independent
  square uses \(2T_iT_j=T_{i+j}+T_{|i-j|}\) with moment zero at odd
  indices and \(1/(1-j^2)\) at even indices. The challenged code uses
  a full shifted Laurent product and Arb square root.
* For a synthetic monomial polynomial with the signed profile entries as
  coefficients, compute \(H_k f\) for \(k=0,1,2,3\) by solving the
  triangular coefficient equations of
  \((k+1)q-(1-x)q'=f\). The reference instead expands
  \((1-t+tx)^j t^k\) and integrates term by term. The contribution from
  \(x^j\) to coefficient \(i\le j\) is
  \(\binom ji(k+i)!(j-i)!/(k+j+1)!\) by the beta integral. All
  coefficients and residuals are checked.

## Scope and assumptions

The tests rely on Python integer arithmetic, the raw input identities,
the exposed dyadic midpoint and radius accessors, and the executing
runtime. The independent elementary-function reference uses no Arb or
FLINT. The challenges deliberately call Arb through python-flint.
The coverage gives evidence about these expressions and precision
settings. It cannot certify every execution of the library, the arithmetic
of an unseen implementation, or a uniform optical chart enclosure.
The reference trace here uses the finite RT table and excludes the analytic
correction. Continuum bounds and propagation of the true correction are
separate proof obligations.
