# Stage 1 high input columns

[Calculation](proof.py) · [Line solver](box.cpp) · [Certificate](certificate.json) ·
[Closed boxes](leaves.json) · [Controls](test_exterior.py)

The estimates hold for every real coordinate outside the low
rectangle, with **all allowed output coordinates included**. These
are bounds for the high columns of the defect of a candidate inverse
that acts as the identity there. They depend only on the
[coarse RT table](../../../output/verification/inputs/rt/RefA.dat),
the equations and the indicated cut and weights. Low columns,
the scalar replacement and nonlinear contraction require separate
calculations.

| Operator | Low \(m,n\) upper endpoints, excluded | Component factors \(H\) | Real high columns inside test rectangle | Accepted boxes | Uniform upper bound |
|---|---|---|---:|---:|---:|
| Primary | 58, 174 | 20, 60, 6, 25 | 6,679,113 | 6,086 | .924048 |
| Constraint | 26, 78 | 1, 1 | 2,873,475 | 2,483 | .794832 |

## Operators and stencils

Put \(t=65/64,\ R=5/4,\ \mu=722873400/2^{32}\) and
\(c_i=2-\mathbf 1_{i=0}\). A field's norm sums
\(H_j c_m c_n t^m R^n (|\Re w|+|\Im w|)\) over its nonnegative
frequencies. Negative time frequencies are conjugate, and radial
Laurent coefficients are even in their signed index.
The spaces are real. Absolute convergence permits checking columns
on finite support and extending by continuity. The \(\ell^1\) induced
norm is the supremum over such real coordinate columns. Denote the
componentwise 1-norm of a complex number by \(|z|_1\).

The selected quadratic term at a field with sectors \(a,b,c,d,e,f,g\)
is
\[
 ((b-d)a-2be+2fg,\ a^2/4-ac+2b^2-c^2,\
    f^2-g^2-b^2-a^2/4+ac,\ 2(bf-cg)).
\]
Here \(a\) is the first field with odd radial degree. The remaining
pairs are the even and odd radial degrees of fields two through four.
Only \(f,g\) have odd time frequency. The primary high columns are
\(J^{-1}\) acting on the derivative of this polynomial plus the
regularized division terms. Differentiate both factors before
adding their signed contributions. For example, the \(c\) column
has multipliers \((0,-a-2c,a,-2g)\). For the constraint system the
three sectors are \(z,h_{\rm even},h_{\rm odd}\), with multipliers
\[
 \big(b-d,\ a/2-c\big),\qquad
 \big(-a/2-e,\ -a/2+2b-c\big),\qquad
 \big(b+d,\ -a/2+2b-c\big).
\]
See [Reiterer and Trubowitz, §§3–5, especially (47)](https://arxiv.org/pdf/1203.3766#page=35).
The signed stencils in the certificate have twice these multipliers
as integer rows, indexed by input sector, output field and background
sector. All fixed coefficients are read as integers in units \(2^{-70}\)
and the dyadics stay exact through this step.

Each division multiplier \(\gamma\) adds
\(2\mu\gamma(-1)^j\) at time displacement zero and radial
displacement \(-1-2j\). The primary division numerators in row order
are \(0,a+2c,-a,2g\) in the input variables. The constraint numerators
are \(0,z\). Retain downward shifts through \(T=121\).

## Full lines and a residual certificate

At input \(m,n\ge0\) treat time \(+m\) alone and sum all **signed**
output frequencies \(s=m+A\), \(-40\le A\le40\). For positive \(m\),
the contribution from \(-m\) has identical cost by conjugation,
cancelling the factor of two in the input norm. Overlap is covered by
the triangle inequality. A time-imaginary unit input rotates the
single-frequency output by \(i\) and leaves the bound unchanged.
At \(m=0\) the calculation directly includes both signs of the output.

At output radial index \(k=n+b\ge0\), form the forcing from the
stencil at \((A,b)\), plus the reflected stencil at \((A,k+n)\)
if \(n>0\). A reflected division shift is impossible since then
\(k+n>0\). Multiply by \(Q R^b\), \(Q=2^{39}\). In these units
the inverse on a fixed output row has the equation
\[
 D_k u_b+\sigma E_k u_{b+h}= f_b-\sigma f_{b+h},\quad
 D_k=\mu(k+1)+is/2,\quad E_k=\mu(k+h-1)-is/2,\quad
 \sigma=(4/5)^h .
\]
Use \(h=2\) on row 1 and 1 otherwise. This identity is obtained by
subtracting the equation \(h\) degrees higher in the triangular
transport system. It preserves the odd degrees in the first row.
The inequality \(|E_k|\le |D_k|\) holds at every degree.

The packed forcing \(\widehat f\) uses coordinate floors, with less
than one unit of error per coordinate. For the reflected term
multiply the packed coefficient at \(k+n\) by
\(\lfloor 2^{48}R^{-2n}\rfloor/2^{48}\) and truncate toward zero.
Its error per part is at most \(1+2^{47-48}+1<3\), using the
checked bound on each packed part. Thus the complex 1-error \(e_b\)
is bounded by 2 units directly, plus 6 when reflected.

Consider a rectangle \([l,r]\times[p,q]\) of one parity sector.
If \(p\le122\), make \(q=p\). Otherwise there is no radial reflection
and all \(b\in[-T,100]\) are common to the box. Propose Gaussian
integers \(v_b\) by an approximate backward solve at the parameter
midpoint. Set them to zero outside the working range. On a high
radial box append **two or one extra equations** through \(b=-T-h\)
with zero proposed solution and zero current forcing. They charge the
residual caused by the last retained coefficients at the truncation.
All equations below those extra ones have identically zero residual,
even if many active output coefficients remain. A singleton with
\(p\le122\) descends to degree zero except at \(p=122\), where the
same last equation must be included.

Write \(L_b\) for the exact residual against \(\widehat f\) at the
midpoint. Throughout the box the Euclidean residual divided by
\(|D_k|\) is bounded by the ceiling of
\[
 \frac{|L_b|_1+\mu(q-p)|v_b+\sigma v_{b+h}|_1/2
       +(r-l)|v_b-\sigma v_{b+h}|_1/4
       +e_b+\sigma e_{b+h}}{\underline D_b}.
\]
Here \(x=\mu(p+b+1)\), \(y=\max(0,l+A,-r-A)/2\), and
\(\underline D_b\) is the lower dyadic rounding of
\(\max(x,y,7(x+y)/10)\) on the \(2^{-32}\) lattice.
The diagonal lower bound follows from
\((7/10)\sqrt2<1\). The code clears the denominator \(5^h2^{32}\)
of every term before evaluating this ceiling. Denote these integers
by \(e_b^*\). Summing the absolute error equations gives one line
estimate
\[
 \sum_{b\ge-n}|u_b-v_b|\le (1-\sigma)^{-1}\sum_b e_b^*.
\]
This argument accounts for the full descent of the inverse even
below the last nonzero proposal. Convert the error to the real
1-norm by a factor \(3/2\). For \(n>0\) all radial multiplicity
ratios are at most one. At \(n=0\) multiply the proposal cost by
\(2-\mathbf1_{k=0}\) and the error by two. The integer output from
a line has an extra common factor 18, so the error multiplier
\(18(3/2)/(1-\sigma)\) is integral for both row types.

The ratio \(t^{|m+A|-m}\) takes its maximum at \(l\). Multiply by
its exact upward rounding in units \(2^{-30}\), sum with row factors
and divide by the input factor, \(18 Q\) and the frequency scaling.
Each recorded rectangle bound is rounded up to units \(2^{-36}\).
The subdivision threshold .72 is a search parameter. A singleton
may exceed it. The final bound uses the actual maximum.
Each record in the leaf file has entries \(l,r,p,q,\) integer bound.
An independent bitset check marks every parity coordinate once and
checks the real column count. The zero-time axis has one real entry.

## Omitted shifts and the infinite rectangle complement

The finite rectangle uses \(0\le m<800,\ 0\le n<2400\). Let \(C\)
be the full signed weighted 1-norm of a row's convolution multiplier,
and \(G=2\mu|\gamma|/(1-R^{-2})\). Submultiplicativity and the norm
of a downward shift bound the retained forcing by \(C+G/R\) and the
omitted forcing by \(G/R^{123}\). In radial weights, the first
difference has norm at most \(1+\sigma\). If \(|D_k|\ge g\)
on its support, summation of the inverse recurrence in complex modulus
gives the operator factor \(3(1+\sigma)/(2g(1-\sigma))\).
Only the starting coefficient of each forced term needs the
denominator bound. Multiplicities can only decrease along the
downward propagation.

For a far input either \(|s|\ge760\), or every possible first
difference index starts at \(k\ge2400-121-2\).
Thus \(g=\min(380,\mu(2400-122))\) works for retained terms.
For the omitted division shifts take \(g=\mu\) on every input.
Sum over rows with component ratios. In each family add the omitted
estimate to the larger of the checked rectangle and the far estimate.
The largest far bound is below .335, and the largest omitted allowance
is below \(3\cdot10^{-10}\). All these comparisons use fractions.

## Arithmetic and checks

The native solver uses signed 64-bit integers, signed 128-bit products
and sums, and binary64 proposals whose accuracy is immaterial. The
latter are checked finite and within \(2^{47}\) after rounding.
Real and imaginary source parts are below \(2^{48}\). Under the
native bounds \(m<1600,n<4800\), all scaled diagonal parameters fit
below \(2^{43}\). Products with a coefficient and \(5^h\le25\)
are below \(2^{96}\), their signed combinations and displacement
sums below \(2^{102}\). The line sum over at most 224 positions with
the error multiplier is below \(2^{122}\) even using denominator
one. The implementation also checks the much tighter bound \(2^{67}\)
before multiplying by the temporal and row weights. With at most
324 lines and frequency numerator below \(2^{31}\), the final scaled
sum fits in \(2^{113}\). Index calculations and individual unpromoted
64-bit expressions are below their signed limits. Compiler assumptions
include C++20, the signed 128-bit extension and agreement with the
64-bit ctypes ABI.

Run these commands from the repository root.

~~~sh
.venv/bin/python -B -S review/rt-independent/exterior/proof.py --workers 8
.venv/bin/python -B -S review/rt-independent/exterior/proof.py --workers 6 --sanitize
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/rt-independent/exterior
~~~

Both driver calls regenerate all boxes and compare the complete files
byte for byte. Use --write to issue the files. The second build traps
undefined arithmetic. Neither build uses a ball library.
The tests additionally build folded real and imaginary columns,
with both time partners, **all** division terms, and an unscaled
triangular solve in 896-bit complex balls. These checks use
python-flint and cover every sector, both axes, the last retained
division shift and the extremal columns. They also reject overlaps,
missing leaves and a mixed-axis box.
