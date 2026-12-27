# Separating the first three scalar residuals

The primary positive nodal stream records seven column maxima per chart.
Its scalar column alone cannot recover the cost at the left endpoint
or the other eight costs divided by their normalized amplitudes.
[This routine](audit_transfer_early.py) reconstructs those 27 individual
costs from the integer fields, using Python integers and rational numbers.
The additional [tests](../../../tests/test_reduced_audit_transfer_early.py)
include a direct rational Chebyshev calculation with signed coefficients.

On these cuts the speed is one and the time step is \(1/250\).
In normalized time \(t\) and \(y\in[0,1]\), the defect to bound is
\[
 (500\partial_t+(y-1)\partial_y+1)m
 - ((cl)n)\left( ((kg)(nn))((2y)l) - 3ld\right), \quad c=l(t,0).
\]
This parenthesization specifies the stages of rounding. The transport
term is formed from the original coefficients. In \(T_j(2y-1)\) the
derivative of \(T_j\) contributes \(4j\) to each positive index \(j-1,
j-3,\ldots\) and \(2j\) to index zero for odd \(j\). This follows
from \(T_j'=jU_{j-1}\) and the cosine expansion of \(U_{j-1}\).
Multiply by \(y-1=(T_1-1)/2\), using
\(T_1T_j=(T_{j+1}+T_{|j-1|})/2\). The code stores four times
the transport term to clear these denominators. The axis evaluation
uses \(T_j(-1)=(-1)^j\).

## Exact products before each rounding

Each power of \(t\) has a symmetric Laurent row, substituting
\(T_j=(z^j+z^{-j})/2\). Only nonnegative indices are stored.
The coefficient mass counts the center once and all other entries
twice, summed over the time powers. It dominates the supremum on
the normalized box and is submultiplicative by convolution.
Input units are \(2^{-104}\). Both working denominators \(U=2^{122}\) and
\(U=2^{152}\) absorb these and the transport and Laurent factors exactly.

For a pair of fields with integer midpoint masses \(a,b\), choose
\(B=256^w\) with \(B/2>\max(a,b,ab)\). A row of radius \(r\) is
evaluated at \(B\) as an integer with exponents shifted up by \(r\).
To encode signed coefficients, add \(B/2\) to each digit, concatenate
their bytes, and subtract the integer with all digits \(B/2\).
For each output time power, take the maximum \(R\) of \(r+s\)
over nonzero contributing row pairs. Multiply the integers, shift
each product up by \(R-r-s\) base-\(B\) digits, and add.
Every resulting Laurent coefficient has magnitude at most \(ab\).
Adding \(B/2\) to each position therefore gives ordinary digits
without carries, recovering the signed convolution exactly.
The checker reconstructs the full packed integer from the decoded
nonnegative modes to check symmetry. No time or radial modes are
dropped from this product.

## Error propagation

Suppose the input errors are bounded in coefficient mass by
\(e/U,f/U\). For the product, the error charge in units of \(1/U\)
before rounding is
\[
 \left\lceil\frac{(a+e)(b+f)-ab}{U}\right\rceil.
\]
For each unrounded numerator \(n\), choose \(q=0\) if \(|n|<U\)
and \(q=\lfloor n/U\rfloor\) otherwise. Verify
\(|n-qU|<U\) directly. A nonzero row of surviving radius \(r'\le R\)
charges \(R+r'+1\) units, covering its \(2r'+1\) coefficients even
when high modes cancel across time pairs. A zero row costs nothing.
Subtraction adds the errors with the absolute scalar multiplier.
The final integer mass plus the accumulated error divided by \(U\)
bounds the defect. This argument only needs the explicitly checked
remainder inequality.

At \(2^{122}\) all 27 prices agreed exactly in a separate comparison
with the earlier implementation. At \(2^{152}\) the same argument gave
strictly smaller prices than even the alternative \(2^{136}\) nodal
witness at **every** one of these nodes. This verifies both inputs to
the separated scalar estimates directly. The main transfer still uses
the two original sets of upper bounds to reproduce their distinct
prices. All three lists are in [the certificate](audit_transfer.json).
