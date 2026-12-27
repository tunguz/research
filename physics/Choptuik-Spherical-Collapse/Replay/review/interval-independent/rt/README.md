# Stage 1 arithmetic audit

**PASS_STAGE_1_PRIMITIVE_CHECKS** on Darwin arm64, Apple clang 21.0.0,
CPython 3.12.16 and NumPy 2.5.5. No signed-product or narrowing failure
was found in the tested Stage 1 kernels. [Results](results.json) give the
counts and SHA-256 of the exercised production sources.

From the repository root, with NumPy, Clang with trapping UBSan, GMP and
the two raw references in `output/verification/inputs/rt` available,
run the following. Set `GMP_PREFIX` to the installation containing
`include/gmpxx.h` and `lib/libgmpxx` if those are outside the default paths.

```sh
.venv/bin/python -B review/interval-independent/rt/audit.py
```

[The runner](audit.py) builds four shared libraries from
[thin wrappers](probe.cpp) including the actual C++ sources. It uses
`-O3 -ffp-contract=off -fsanitize=undefined -fsanitize-trap=undefined`.
The Python oracles use unbounded integers and rational numbers. No saved
certificate or inverse proposal is an input. The kernel tables, layouts,
profiles and test moduli are supplied by the implementation under test.
The claims below assume the two specified systems, pinned tables, ordinary
little-endian C ABI with 32-bit int and 64-bit long, signed 128-bit compiler
support, correctly aligned buffers and lengths from the Python drivers.
They do not apply to arbitrary foreign calls.

## Residual

For all 22 field parameters from [res.cpp](../../rt-independent/residual/res.cpp)
and its driver, Python checks distinct odd moduli \(2^{61}<p<2^{62}\)
and \(g^{2^{31}}=-1\bmod p\). Each prime factor therefore has an element
of order \(2^{32}\), hence exceeds \(2^{32}\). Two prime factors counting
multiplicity would exceed the allowed modulus.

With \(R=2^{64}\), all Montgomery inputs are canonical residues. Addition
is below \(2^{63}\), and ordered subtraction has no borrow. Newton's inverse
iteration and the low word of the reduction deliberately use unsigned
arithmetic modulo \(R\). For \(x=ab<p^2\), \(v=-xp^{-1}\bmod R\),
\(x+pv<2^{124}+2^{126}<2^{127}\) and division by \(R\) is exact.
The quotient is below \(2p\), so one conditional subtraction suffices.
The C++ tests decode signed decimal GMP inputs including negative multiples,
products, differences, repeated doubling and powering, comparing 9,350
input pairs against Python. Both transform directions on 1,024 and 4,096
points agree with direct sparse monomial sums on 225,280 entries, including
the unnormalized backward transform.

Let \(M\) sum absolute real and imaginary parts of all reflected coefficients
in integer units. Each coefficient of a quadratic product has magnitude
at most \(M^2\) by the triangle inequality. The four coefficient sums
in absolute value are bounded by 24, 17, 17 and 16 respectively.
Thus the centered CRT representative is unique if \(P>48M^2\), with
\(P\) the product of the moduli. The runner separately reads and hashes
the refined dyadics, obtains \(M\) directly and verifies
\(\lfloor P/(48M^2)\rfloor=10409055454639767\). The native CRT lift
matches exact centered reduction on 265 examples including both transitions
across the half-product. All large CRT and weighted sums use GMP integers.
At the actual sizes, the largest transform allocation per vector is
\(1024\cdot4096\) entries and \(2TD=2^{23}\), well inside signed int.
This argument uses the given polynomial rows and Fourier correspondence.

## Finite inverse

In [matrix.cpp](../../rt-independent/inverse/matrix.cpp), a raw signed
word is \(2^{64}\mathrm{hi}+\mathrm{lo}\), in range including the negative
endpoint. C++ division by \(2^{71}\) truncates toward zero. Subtracting
one precisely for a negative remainder produces floor even at the most
negative word. This is checked in 5,023 cases. The distinct source of error
from multiplying by a **floored** nonnegative weight has either sign.
If \(W=\lfloor S t^a R^b\rfloor\), the absolute error of
\(\lfloor zW/2^{71}\rfloor\) relative to \(zSt^aR^b/2^{71}\) is
at most \(1+|z|/2^{71}\), for either sign of \(z\). Both components and
two neighboring forcings are covered by \(4(b_*+1)\) where
\(b_*=\max(1+\lfloor |z|/2^{71}\rfloor)\). The driver adds the last
four units to the native loss.

All 36,612 weights agree with exact rational floors. The full kernel
tables have magnitude below \(2^{80}\) and division coefficients at
most 2. Thus the four signed copies and the division term total less
than \(2^{84}\) before absolute value. A checked 128-bit multiply precedes
the floor, and the result must be below \(2^{55}\) in magnitude.
Oversized weights fail on both systems. With diagonal components below
\(2^{38}\), trial coordinates at most \(2^{56}\) and coefficients
at most 25 and 16, the signed 64-bit forcing combination is below
\(41\cdot2^{55}<2^{61}\). Clearing the denominator uses 128-bit products
and the total absolute residual is below \(2^{103}\). The output multiplier
is at most 16, so even adding \(2^{50}\) stays below \(2^{61}\).
With loss below \(10000+4\cdot32\), the driver's weighted budget is
bounded by \(110000\cdot(128\cdot64\cdot6+1)\cdot10132<2^{50}\)
using \(\mu_A>1/6\). Parameter-column assignments agree with pre-conversion
Python integers and peak below \(2^{54}\).

On 18 sampled non-parameter columns the oracle extracts native proposals,
sums signed source partners independently and evaluates 319,529 complex
equations in integers. It checks each column's maximum residual fee
and forcing loss, without assuming correctly rounded floating proposals.

In [dot.cpp](../../rt-independent/inverse/dot.cpp), compression by signed
C++20 right shift after adding \(2^{22}\) implements nearest rounding
with ties toward positive infinity. The truncation budget uses absolute
values, including for negative coefficients. With fewer than \(2^{17}\)
rows and weights at most \(2^6\), truncation per column is below
\(2^{45}\). Before testing proposal mass, at most 40,000 signed 32-bit
inputs, widened before absolute value, give mass below \(2^{47}\),
cost below \(2^{92}\) and width below \(2^{97}\). After the guard, mass
is below \(2^{31}\), hence each partial dot is below \(2^{62}\) in
magnitude. The identity subtraction costs at most \(2^{61}\). The
weighted sum is below \(2^{86}\), cost below \(2^{76}\) and width
below \(2^{81}\). Thus the largest shifted ceiling numerator plus
denominator is below \(2^{126}+2^{90}<2^{127}\). Each stored ceiling
is checked below \(2^{62}\).

All six native outputs agree with exact sums in 192 accepting cases,
including both signs at 109,999 rows and signed half ties. The runner
also verifies the bound against the original uncompressed dot. Twelve
bad range or budget inputs must be rejected.

## Exterior and geometry

For [box.cpp](../../rt-independent/exterior/box.cpp), the driver checks
profile magnitudes below \(2^{47}\) and our run checks all generated
profiles. A mirror multiplier is floored on a \(2^{48}\) grid. Its
product with a signed profile is formed in 128 bits before truncation
toward zero. The resulting absolute error against the exact multiplier
on the integer profile is below \(1+2^{47-48}=3/2\). Including the
original profile floor adds at most one per component. The six extra
units cover both components, and two more cover the direct profile.
The test includes 3,526 negative mirror inputs.

The native range guards give \(k\le4899\), all diagonal and displacement
components below \(2^{42}\), trial magnitudes at most \(2^{47}\), and
mirrored source coordinates below \(2^{48}\). Midpoint and variation
calculations are exact with the prescribed parity. Multiplications
involving a trial and a diagonal are widened before multiplication.
Each component of the cleared residual is below \(2^{97}\), and residual
plus drift and fees below \(2^{99}\). The lower denominator is above
\(2^{31}\) and below \(2^{48}\), using
\(0.7(x+y)\le\sqrt{x^2+y^2}\) for nonnegative \(x,y\). There are
at most 224 steps. Thus summed ceilings are at most \(224\cdot2^{68}\),
norm below \(2^{57}\), and the line bound before its range test below
\(2^{85}\). The factors \(27W/(W-V)\) are exactly 75 or 135. Accepted
line bounds are below \(2^{67}\), with at most 324 lines, weights at
most 60 and temporal factors below \(2^{31}\), giving cost below
\(2^{113}\). The test reconstructs 400 single-line box charges using
the native floating trial as a candidate only. It bounds affine residuals
at all 183,234 tested corners. Convexity extends the corner maximum to
the rectangle.

For [echo.py](../../rt-independent/geometry/echo.py), the rational
Machin bracket contains a narrower independent bracket from
\(\pi/4=\arctan(1/2)+\arctan(1/3)\). Fourteen exponential enclosures
contain rational Taylor brackets computed at \(x/16\) followed by
four squarings. In general the production upper tail is valid since
after the first omitted term each ratio is at most \(y/(N+2)<1\)
at the rounded-up nonnegative argument. Signed decimal floors and
ceilings are tested on five values. Each complex rotation has Euclidean
norm one, and each pair of component floors introduces error below
\(\sqrt 2\). Thus \(2\,\mathrm{len}(p)\) covers accumulated Horner error.
Adjacent stereographic samples have angular gap at most \(2/N\) by
differentiating \(2\arctan t\), including quarter turns. Linear interpolation
adds at most \(\|p''\|_\infty/(2N^2)\). Exact rational evaluations at
228 sample points check rotation and circle containment.

## Limits

These are range arguments and deterministic differential tests. The
underlying PDE estimates, polarization identities, complete nonlinear
contraction and all inverse columns, rectangles and dense transforms
have not been independently recomputed here. A passing sanitizer run
covers only executed paths. Python, NumPy, GMP, compiler, ABI, thread
execution and input integrity remain trusted. This audit does not test
the legacy signed interval kernels or certify the entire theorem.
