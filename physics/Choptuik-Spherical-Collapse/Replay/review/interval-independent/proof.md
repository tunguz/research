# Arithmetic claims and their verification

This note distinguishes an identity valid throughout a stated domain from a
measurement on a particular build. See [the report](README.md) for the
verdict, receipts and replay. The scope is the replacement verifiers and
their local extensions.

## 1. Directed endpoints

Let \(U\) be rounding to binary64 toward positive infinity, with gradual
underflow. Write \(D(t)=-U(-t)\). The hypotheses here are finite ordered
inputs, exact sign changes and comparisons, no reassociation, no fused
contraction, and rounding of each indicated operation in the active mode.
An invalid operation, division by zero or overflow disqualifies the
calculation. A nonfinite operand is outside the contract even if a later
comparison could discard it. For finite results, \(D(t)\le t\le U(t)\)
also holds in the subnormal range. Either sign of zero denotes zero.

An interval may store \((a,b)\) or \((-a,b)\) for \([a,b]\). For
\(X=[a,b]\), \(Y=[c,d]\), the following real extremal pairs are to be
rounded down on the left and up on the right.

| Operation | Pair | Restriction |
|---|---|---|
| \(-X\) | \((-b,-a)\) | exact |
| \(X+Y\) | \((a+c,b+d)\) | |
| \(X-Y\) | \((a-d,b-c)\) | |
| halo of radius \(e\) | \((a-e,b+e)\) | \(e\ge0\) |
| \(X^2\) | \((\max(0,a,-b)^2,\max(-a,b)^2)\) | |
| \(1/X\) | \((1/b,1/a)\) | one strict sign |
| \(X/k\) by direct division | \((a/k,b/k)\) | \(k>0\) |

Negating the inputs before the lower-end operation implements \(D\).
The stored-negative form can instead add upper bounds directly. The
minimum absolute value is the distance to the interval. Hull and
intersection use max and min with the order reversed on the stored
negative endpoint. A disjoint intersection must raise. Intersecting two
bounds also requires a proof that both apply to the **same** value.
Adjoining zero encloses multiplication by any scalar in \([0,1]\).

Reciprocation is decreasing on either half-line. Only
[range.hpp](../trapping-independent/range.hpp) accepts both signs.
[interval.hpp](../escape-independent/trapping/interval.hpp) and
[bounds.hpp](../negative-independent/bounds.hpp) require positivity.
For interval division the oracle first rounds the reciprocal outwards
and then rounds the product with that interval. These endpoints may be
wider than one rounding of the exact quotient. In the rational constructors
the integer conversions must be exact. The first header takes 32-bit
integers and requires the caller to supply a nonzero denominator. The
second explicitly enforces \(|n|\le2^{53}\), \(0<d\le2^{53}\).

### Products and the historical failure

The image endpoints of \(XY\) are the minimum and maximum of
\(ac,ad,bc,bd\). This follows by iterating affine interpolation in each
variable. For nonnegative, nonpositive and straddling intervals the pairs
of extrema simplify as follows. The overlapping zero cases agree.

| \(X\) versus \(Y\) | \(c\ge0\) | \(d\le0\) | \(c<0<d\) |
|---|---|---|---|
| \(a\ge0\) | \(ac,bd\) | \(bc,ad\) | \(bc,bd\) |
| \(b\le0\) | \(ad,bc\) | \(bd,ac\) | \(ad,ac\) |
| \(a<0<b\) | \(ad,bd\) | \(bc,ac\) | \(\min(ad,bc),\max(ac,bd)\) |

For any real \(s<0\), \(sX=[sb,sa]\). In the stored-negative
representation \((n,p)=(-a,b)\), this gives

\[
(n',p')=\big(U((-s)p),U((-s)n)\big).
\]

For \(s\ge0\) use \((U(sn),U(sp))\). Keeping the old order with
\(s<0\) reverses a nondegenerate interval. Sorting afterwards is unsafe
because each endpoint was rounded in the wrong direction for its new
role. A check of order alone also misses errors such as rounding a
positive inexact lower product upward. The mutation tests include that
ordered case.

### Symbolic check on source branches

[signs.py](signs.py) reads the multiplication function bodies from the
three pinned headers, [annulus.hpp](../trapping-independent/annulus.hpp)
and both historical source revisions. It supplies small replacement
interval layouts and replaces scalar types by endpoint symbols and
maximum by formal union. The extracted-program hash is in
[signs.json](signs.json). Constructor layouts, sign conventions and the
selection of source fragments require inspection. This is a check of the
formulas under their arithmetic semantics. The separate native test
compiles the unmodified subjects.

A symbol is a signed input endpoint until it participates in a product.
The product becomes a singleton representing \(U(\pm x_i y_j)\).
An outward maximum stores the union of candidate sets. Outer negation
changes the polarity of the entire expression. Tests on an endpoint use
its prescribed sign. Unsupported products or maxima fail. For each
output the upper endpoint and negative lower endpoint must have positive
outer polarity, with respectively only plus and only minus products
inside the rounding operator. This also checks where the negation is
placed relative to rounding.

For either sign \(\sigma\) build a graph with the four vertices
\(\sigma x_i y_j\). An edge goes from a smaller to a larger value.
Move from \(x_0\) to \(x_1\) at fixed \(y_j\) when
\(\sigma y_j\ge0\), and in reverse when \(\sigma y_j\le0\).
Use the symmetric rule for the other factor. A scalar identifies the
two endpoints of its factor. Taking the transitive closure is sound by
transitivity of real order. **Every vertex must reach an emitted
candidate**. Thus the maximum of the rounded candidates dominates the
exact maximum. Conversely every candidate is a true corner, so by
monotonicity the endpoint is exactly the upward-rounded maximum.
The graph test is sufficient and can be incomplete on degenerate inputs.

The six possible ordered endpoint sign pairs are
\((--),(-0),(-+),(00),(0+),(++)\). They exhaust comparisons to zero.
Every sign pair has 36 combinations for two intervals, 18 for a scalar
or a second interval constrained to be nonnegative. The current headers
and annulus give 72, 126 and 72 cases respectively for the released
flow, second trapping verifier and second negative verifier. All 270
were discharged. The fixed legacy source passes 72 further cases.
Only the pre-fix left-scalar branch has undischarged cases, precisely its
six negative-scalar classes. This does not assert failure on every
degenerate box. The compiled containment witness proves actual failure.

## 2. Nonlinear primitives

The tail inequalities below are also evaluated as integer comparisons
in [oracle.py](oracle.py). A bound for a real polynomial or series
remainder applies to the exact argument. The computed interval may be
slightly wider than the nominal argument domain. The enclosing evaluation
need only include the exact polynomial at that argument.

* **Released exponential.** On \(0\le x\le8\) put \(z=x/128\).
  The Horner numerators are \(8!/j!\) through degree eight. The
  positive omitted tail is at most \(2/(16^9 9!)<2^{-53}\) by
  comparison of successive terms. Seven interval squares give \(e^x\).
  Positive reciprocation handles negative arguments. Splitting a
  straddling input at zero and taking the outer endpoints is valid by
  monotonicity. For a proposed log interval \([s,t]\) the actual code
  requires \(\operatorname{hi}(\exp(s))<a\) and
  \(\operatorname{lo}(\exp(t))>b\). A libm error estimate is unnecessary.
  A proposal outside the exp range can cause a refusal.
* **Second trapping exponential.** For \(0\le x\le10\),
  \(i=\lfloor256x\rfloor\) lies between 0 and 2560. Scaling by 256
  is exact. The subtraction \(r=x-i/256\) is exact by the factor-two
  subtraction lemma when \(i>0\), and trivial otherwise.
  The degree-12 step for \(e^{1/256}\) costs at most
  \(2/(256^{13}13!)<2^{-104}\). Induction over products encloses
  every knot. The degree-five cell polynomial costs at most
  \(2/(256^6 6!)<2^{-56}\). The static grid must first be built
  under upward rounding. The probe does so after entering that mode.
* **Second trapping logarithm.** Exact power-of-two rescaling on
  \([2^{-20},2^{20}]\) gives \(x=2^k y\), \(1\le y<2\).
  Evaluate \(\log y=2\sum_{j\ge0}u^{2j+1}/(2j+1)\),
  \(u=(y-1)/(y+1)\), also at 2 for \(\log 2\). Since
  \(0\le u\le1/3\), the omitted positive tail after \(j=24\) is at
  most \(2(1/3)^{51}/(51(1-1/9))<2^{-80}\). The sign of the
  multiplier \(k\) matters here.
* **Negative transport.** On \([0,1/64]\) successive terms of the
  alternating exponential series decrease. The degree-eight and
  degree-nine partial sums bracket \(e^{-x}\) pointwise. Their
  interval hull therefore encloses the full image. For \(0\le x<1\),
  \(e^x-1\le x/(1-x)\) by the geometric series. The denominator of
  the latter is evaluated as \(-U(x-1)\le1-x\), positive throughout
  the binary64 domain in question. Upward division is safe. This is
  an upper bound only.
* **Moments and accumulated errors.** For order \(p=1,2,3\), let
  \(A\) bound the unnormalized integral to the left edge \(i\),
  and \(X\) bound the signed field on that cell in mesh units. The
  right normalized value lies in
  \((A+X((i+1)^p-i^p)/p)/(i+1)^p\). At an interior coordinate \(t\)
  the normalized average is a convex mixture of the left average
  and a value in \(X/p\), with left weight \((i/t)^p\).
  The weight ranges from its right-edge value to 1. The hull of
  the left and right enclosures suffices, with \(X/p\) at the axis.
  Mesh powers in the tested range through \(4096^3\) are exact in
  binary64. The earlier flow uses signed int powers only through
  \(1024^3\). The two-component upper sums, joins and block products
  use nonnegative factors. No arbitrary signed multiplier is permitted
  on this upper-only type.

## 3. Independent reference calculations

### Native binary64

[binary.cpp](binary.cpp) passes bit patterns through real overloads.
[binary.py](binary.py) compares their answers to unbounded integers.
Measure all values in units \(2^{-1074}\). For exponent field \(e>0\)
and fraction \(f\), the magnitude in units is
\((2^{52}+f)2^{e-1}\), and for \(e=0\) it is \(f\).
For nonnegative rational units \(n/d\), set
\(q=\lfloor n/d\rfloor\), \(j=\max(0,\operatorname{bitlength}(q)-53)\).
Dropping \(j\) bits gives the lower representable magnitude. Increment
its **encoded word** for upward rounding exactly when the discarded
remainder is nonzero. This also handles carries to a new binade and the
subnormal transition. Clamp to the largest finite value or infinity
as appropriate. Reverse direction for negatives. The two zeros are
identified only for mathematical comparison. Between builds the raw
streams, including signed zeros, are compared byte for byte.

For finite basic operations the test requires the predicted endpoints,
including exact Boolean answers. For moments and two-component
majorants it requires outward inclusion. For nonlinear routines it
checks inclusion of independent enclosures. The reference exponential
reduces \(|x|\) by 256 on \([-16,16]\). Recursively round each term
down and up on a fixed integer lattice, with tail after \(j\) bounded
by \(2/(16^{j+1}(j+1)!)\). Stop when this is at most one lattice unit.
Add that unit above, square eight times with integer floors and ceilings,
and reciprocate for a negative argument. For log, exponentiate the
**returned** endpoints and prove the desired inequalities. This method
does not use the operating system math library or FLINT.

Each native request starts with cleared flags. The real exit guard must
reject an exceptional calculation. Wrong rounding mode and individual
flags are injected separately. Underflow and inexact alone are allowed.
For the legacy controls the adapter supplies the environment check.
These probes exercise isolation and do not establish that unrelated code
can never disturb the environment during long jobs.

### Real and complex balls

[balls.py](balls.py) uses FLINT as the test subject. The reference reads
the exact dyadic midpoint and radius separately and compares against
their sum and difference. It never substitutes the library's outward
exported endpoints for the ball itself. This avoids hiding a miss behind
a second outward rounding. Basic operations use exact extrema over the
**represented input balls**, including all four products, both orders of
scalar multiplication, and the strict-sign denominator alternatives.
Containment and comparison predicates must have no false positives.
An intersection has to cover the exact intersection. A hull has to
cover both operands.

Elementary function tests use the independent exponential above, the
positive atanh series at \(9/11\) for \(\log10\), and squaring or
raising to the 32nd power for roots. The log series uses a geometric
majorant with ratio \(81/121\). For trigonometric functions the
reference uses
\(\pi=16\arctan(1/5)-4\arctan(1/239)\), alternating remainders,
and directed Taylor evaluation on \([0,1]\) with the next term
bounding the remainder. Integer quadrant identities handle the rest.
A signed impulse at index 1 gives the DFT values
\(-2e^{-2\pi i j/n}\), with opposite sign in the exponent and a
factor \(1/n\) for the inverse. The test propagates the rotation on
an integer lattice and resets at exact axes, using exact halves at
multiples of 30 degrees where applicable.

Polynomial, matrix, series and complex examples use exact rational
**points**. The reference uses schoolbook convolution, Gram sums, known
Taylor coefficients and, for \(B=(1+i)(I+uv^T)\), the identities

\[
 \det B=(1+i)^n(1+v^Tu),\qquad
 B^{-1}=\frac{1-i}{2}
 \left(I-\frac{uv^T}{1+v^Tu}\right).
\]

An 81 by 81 example tests every inverse entry. These examples give
finite controls on the black-box library. Algorithms, thresholds and
operands can differ on the production problems.

## 4. Certification of both complete quadrature rules

[gauss.py](gauss.py) calls the same root-and-weight API as
[axis_cross.py](../retention-independent/axis_cross.py) at degree 640
and 320 bits, and [edge.py](../escape-independent/boundary/edge.py)
at degree 520 and 384 bits. The returned endpoints are candidates only.
The following rational verification is applied to every pair.

Use \(P_0=1,\ P_1=x\) and the Legendre recurrence
\(kP_k=(2k-1)xP_{k-1}-(k-1)P_{k-2}\).
At a dyadic center \(m\) the program starts exactly and floors at every
step on the grid \(1/S\), \(S=2^{b+2n+96}\) for working precision \(b\).
In lattice units the error is at most
\(2E_{k-1}+E_{k-2}+1\le3^k\), by induction for \(|m|\le1\).
Thus both final values are enclosed using \(3^n/S\).
For the derivative bounds, \(|P_k|\le1\) on this interval by the
integral representation as the average of
\((x+i\sqrt{1-x^2}\cos t)^k\) over \(0\le t\le\pi\).
Telescoping \(P'_{j+1}-P'_{j-1}=(2j+1)P_j\) gives
\(\|P_n'\|_\infty\le n(n+1)/2\le n^2\). Applying the same expansion
to the derivatives yields \(\|P_n''\|_\infty\le n^4\).

For the proposed root interval \(X=[m-r,m+r]\subset(-1,1)\),
compute a derivative box \(D\) at \(m\) by
\[
P'_n(m)=\frac{n(P_{n-1}(m)-mP_n(m))}{1-m^2}
\]
and widen by \(n^4r\). Require \(0\notin D\) and
\(J=m-P_n(m)/D\subset\operatorname{int}X\), with the numerator
also enclosed. For either endpoint \(t\) of \(X\), the mean value
theorem gives \(P_n(t)=d(t-(m-P_n(m)/d))\) for some \(d\in D\).
The endpoint signs are opposite. The derivative sign gives uniqueness
and a second application gives membership of the root in \(J\).
Strict disjointness of all \(n\) boxes in their returned order accounts
for all roots.

Recenter \(J\) at a finer dyadic point \(y\), explicitly bounding the
distance to both ends. Enclose \(P_{n-1}(y)\) by the same recurrence and
widen by \(n^2\max_{t\in J}|y-t|\). At the root \(\xi\), the usual
Legendre weight \(2/((1-\xi^2)P_n'(\xi)^2)\) is
\(2(1-\xi^2)/(nP_{n-1}(\xi))^2\). Exact extrema of the squares give a
positive denominator and an enclosure contained in the returned weight
ball. [The receipt](gauss.json) records the digests of the tested balls.
This verifies these particular nodes and weights. Quadrature truncation,
the integrands, and the full matrix contractions using them require
separate estimates.
