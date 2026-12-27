# Stage 4 arithmetic at the call sites

Both the optimized and undefined-behavior-sanitized builds passed the
[checks](check.py) on arm64 with Apple Clang 21.0.0. The [receipt](receipt.json)
lists the sources, Python version, compiler and results. The controls use
independent integer or rational arithmetic. They take no saved numerical
answers as inputs. Each native build is checked separately against the
oracle. Counts in the table are per build.

| Subject | Checks | Result |
|---|---:|---|
| [Nodal charges](nodal.py) | 450 signed tensors, 3,150 inequalities | No undercharge |
| [Phase extraction](phase.py) | 98,308 integer comparisons | Exact |
| [Phase weights](ranges.py) | 207,198 entries | Within conversion allowance |
| [Spatial basis](ranges.py) | 2,633,351 entries | Within analytic budget |
| [Signed integer conversions](ranges.py) | 1,498 | Within conversion allowance |
| [Annulus products and seam](annulus.py) | 95,040 interval inclusions | All enclosed |

Two additional builds deliberately lose the overall sign in the GMP
digit decoder. They undercharge 246 of 924 flow comparisons and 248 of
770 negative comparisons. The script rejects either mutant if it fails
to exhibit an undercharge. These mutations apply only in the scratch
directory.

From the repository root, use Python 3.12, Clang with C++20 and UBSan,
zlib, GMP and gmpxx. Set GMP_PREFIX if the installation lies outside
the default search path.

~~~sh
.venv/bin/python -B -S review/interval-independent/calls/check.py
~~~

The runner uses tmp/interval-independent/calls for generated sources
and executables. The oracle needs only Python's standard library.
The native probes include the relevant production functions in small
executables. The stencil probe reproduces the field size, parser and
precision substitutions of the shape build. The local range probe
specializes just the constants needed by the tested basis and parser.
The tests do not rely on the FFI for native execution.

## Signed packing and residuals

The [flow product](../../escape-independent/flow/products.cpp) stores
both halves of an even Laurent row. The [negative kernel](../../negative-independent/node_costs.cpp)
stores one half and mirrors it during packing. Let M and N be the
integer absolute masses of the rows summed over the whole two input
fields, counting mirrored coefficients twice away from frequency zero.
With common powers of two removed, of total exponent s, each exact digit
before rescaling is bounded in magnitude by MN/2^s. This also bounds
every partial sum of the convolution by the triangle inequality.

* In the byte implementation the radix exponent is the next multiple of
  eight strictly above bitlength(MN) minus s. The limb implementation
  rounds bitlength(M) + bitlength(N) minus s strictly up to a multiple
  of 64. Thus every signed digit is strictly inside half the radix.
  The zero-product case exits before packing. The size checks reject an
  unsupported encoding.
* Work first with the absolute packed integer. If a signed digit in this
  representation is negative, the corresponding ordinary digit has the
  high bit set even after an incoming borrow of one. The only boundary
  case, a zero digit with incoming borrow, becomes radix minus one and
  passes a borrow on. Equivalently the sign of the ordinary digit's high
  bit determines the borrow into the next position. Adding back that
  incoming borrow and reducing to the signed range recovers the digit.
  The limb code implements this by complementing and adding one exactly
  when needed. Restoring the sign of the whole packed integer is essential.
* A row product omitted when the two bit lengths sum to at most P has
  mass below one output lattice unit after division by 2^P. An included
  row of radius R loses at most (2R+1)/2 units by nearest rounding or
  2R+1 by truncating magnitude. The two implementations pay R+1 and
  2R+1 respectively when bits are discarded. Input errors A and B,
  already in the integer scale, cost an additional ceiling of
  (MB+NA+AB)/2^P. Signed scalar multiples scale the error by absolute
  value. Differentiation and axis evaluation require exact inputs.
* The highest product uses eight fields, so the shape degrees are at most
  8 times 23 in time and 8 times 272 plus one in radius. Ordinary fields
  have corresponding limits 128 and 1537. The positive driver enforces
  step in {250,500} and 34-bit speed bounds inclusive of 2^34.
  The negative producer supplies step 250 or 500 and speed 1 or 4.
  These keep all scalar factors within the declared integer types on
  the tested LP64 platform. The negative program relies on its driver
  for these limits.

The oracle expands T_j into powers of x = 2y−1. It multiplies in the
ordinary bivariate power basis and differentiates using 2 d/dx.
For example it uses (y k² q)' + k² q − k source for the two flux
expressions before division by two. The binomial expansion of
cos(theta)^j recovers the exact Chebyshev mass at the end. Cases include
all-zero fields, dyadic ties, small omitted pairs, cancellations,
high modes, sparse rows and large rational speed denominators. The
separate phase check solves the rational Vandermonde system, including
the eighth-order terms, axis values and all signed time faces.
The largest absolute multiplier in the actual 81-element phase matrix
is 8,601,600. Negation before mpz_submul_ui is safe.

## Floating range generators

The two range passes use nearest rounding with analytic padding.
[The flow implementation](../../escape-independent/flow/range.cpp)
enters upward mode for its basis and returns to nearest mode for the
vertex calculation. [The negative implementation](../../negative-independent/ranges.cpp)
uses a fixed-point recurrence followed by nearest conversion. Both need
ordinary evaluation order, disabled contraction and gradual underflow.
The negative generator checks the nearest mode and exception flags on
each worker. Its fixed-point recurrence truncates toward zero and each
local error is at most 2^-60. On the interval from −1 to 1 the error
propagation factor after l steps is at most l+1, by the sine quotient
for U_l. Hence the recurrence error at degree j is at most
j(j−1)/2^61, leaving room below 2^-44 for the final conversion through
degree 272. The flow basis stores a lower bound and checks width 2^-34.

For the flow cardinal polynomial each of eight factors has constant
term bounded by 32768 and slope 4. All intermediate numerator magnitudes
fit the bound 70 times 32768^8, below 2^127. The negative Bernstein
calculation has corresponding numerator bound (16 times 384)^8 and
denominator bound 70 times 8! times 384^8. Its five-point integer
stencil has maximum absolute row sum 64. Each signed limb is bounded by
64 times 10^30 before normalizing. Bringing the limb signs into
agreement avoids loss from cancellation in the floating conversion.

The probes invert the Vandermonde at h/8 exactly and transform monomials
to the two target bases. They include all tiles of the 17 denominator
grids in the script and six boundary/interior tiles at denominator 4096.
For the radial basis, a direct exact recurrence at every vertex of the
tested grids checks the numerical bounds above. The rational margin
checks use u = 2^-52 throughout, allowing integer casts to either
adjacent binary64. They confirm the charge inequalities in the
[flow](../../escape-independent/flow/range.md) and
[negative](../../negative-independent/ranges.md) error analyses at that
more conservative precision, including a final allowance of 64u.
The relative-error accounting applies to normal arithmetic. The flow
uses an additional absolute subnormal allowance and the negative path
rejects an underflow flag.

## Directed consumers and conversion boundaries

* The [flow](../../escape-independent/flow/sweep.cpp) and
  [negative](../../negative-independent/kernel.hpp) upper comparisons
  accumulate nonnegative magnitudes and rates. A denominator such as
  1−v is formed by negating an upward evaluation of v−1. The damping
  charge uses the lower endpoint of the damping in the subtracted
  term. The mesh values i/n are exactly dyadic and moment powers
  through 1024³ fit signed 32 bits. Negative-side times_pos receives
  nonnegative second operands. In particular reconstruction intersects
  d with rJ, where r and J are nonnegative, the lapse average is
  positive, and the clipped ratio and its positive reciprocal factors
  are nonnegative. The joint tests multiply lower requirements by
  negative 1000 in upward mode, with both closed knot neighbors covered.
* The flow cutoff for d at 10^100 requires a domain argument.
  As in [the sweep proof, §7](../../escape-independent/flow/sweep.md),
  on the chord to the true state L ≤ exp(guard) < 3, so R ≤ 3.
  Integration in R gives d ≤ 2 sup G sup |N|². These two suprema are
  computed before d and independently of the cutoff. The retained
  400-path summaries have both below 100. The five base, signed-cut,
  predecessor and small summaries and the two auxiliary passes inspected
  locally have |N| below 13 and G below 7. For the latter two, inspect
  entries 6 and 8 in the final lists printed at 128 zero and 128 first
  by local.py when regenerating. This inspection of prior logs is
  separate from the synthetic arithmetic replay.
* In the [annulus](../../trapping-independent/annulus.hpp), scale takes
  a nonnegative first argument, including zero for endpoint evolution.
  The optimized signed product branches on both signs. The tests
  exercise product, scale, span, advance and the physical negative
  boundary term −2 r p², with signed zeros and subnormal cases. The
  [other trapping solver](../../escape-independent/trapping/crossing.cpp)
  also applies −2 to a radius interval in the seam flux and in the area
  derivative. Both use signed overloads. Mesh times and non-dyadic
  radial positions use interval rationals. The largest 32-bit annulus
  denominator there is 100 times 4096². The newer solver explicitly
  promotes the corresponding products to 64 bits. In the new
  [restart](../../trapping-independent/restart.hpp) the sorted center
  of each interval can be rounded because the full distance from that
  center enters the remainder. The sign of the prefix moment expression
  is retained inside interval arithmetic.
* [Python conversion checks](interfaces.py) exercise 2,356 signed
  brackets, 2,356 upward radii and 189 time boxes, including transitions
  between subnormal and normal numbers. The earlier crossing solver
  serializes finite results using 17 significant decimal digits after
  restoring nearest mode. The independent leaf program uses exact
  hexadecimal doubles. Decimal round trips still assume a conforming
  formatter and parser on the former path.
* The [early optical trace](../../negative-independent/early.py) uses
  unbounded integer products and floor/ceiling division at 320 bits.
  The checks cover 12,975 binary operations, roots, signed absolute
  bounds and rejection of nonpositive denominators. For the 8,192-point
  transform the test independently encloses all 8,192 real and imaginary
  twiddle components of the half-table. It derives π from
  4(atan(1/2)+atan(1/3)) and evaluates sine and cosine by Taylor
  intervals at 448 bits. The remainder after degree 180 is below
  4^181/181! < 2^-448. Separate rational series check 32 log and 32
  exponential bounds in the section clock and join.

## Scope

The C++ flow and earlier crossing drivers use Clang with
-frounding-math and -ffp-contract=off. The later annulus uses
-ffp-model=strict and disabled contraction. The negative transport
explicitly disables fast math. The conclusions assume those modes, the
tested ABI and alignment, readable finite inputs in the prescribed
formats, GMP with 64-bit limbs and no nail bits, and correct compiler,
runtime and integer library behavior. Optimized builds and UBSan
exercise the selected native calls, without instrumenting GMP itself.

This is a primitive and call-site audit. It does not independently
rederive every cell, every phase path, the downstream continuum
arguments or the Arb/FLINT library. The numerical controls sample the
packed products and conversion inputs. They do not establish correctness
for arbitrary external callers or untested compiler settings.
