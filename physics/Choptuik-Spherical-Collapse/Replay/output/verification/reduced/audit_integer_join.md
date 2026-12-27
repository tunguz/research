# Connecting the integer product run to the continuous estimates

[Postcheck](audit_integer_join.py) · [Tests](../../../tests/test_reduced_audit_integer_join.py) ·
[Continuous estimates](audit_transfer.md) · [Earlier product runs](audit_positive.md)

The product generator proves enclosures on raw proposals. The
postcheck uses the Python standard library to determine whether those
enclosures suffice for the two complete sets of earlier transfer inputs.
It has no role in generating the enclosures. A postcheck on supplied
numbers alone could accept artificially small values. Regenerating the
products and binding the resulting stream to this check are essential.

## Packet and chart identity

Traverse the [rational atlas](audit_node_schedule.py) in physical order.
Each record gives a chart key and nine triples of decompressed packet
hash, positive integer denominator, and seven nonnegative integer
numerators. In fixed-grid mode at precision \(b\) the denominator
must be \(2^{b+1}\operatorname{den}(\beta)\), with \(\beta\) the
exact reduced speed at that particular node. The optional general mode
allows a positive denominator chosen by the producer.

The table key and the local node index determine the packet location
and \(\beta\) independently of the prices. Demand identical speed,
packet hash, denominator and seven numerators at every repeat of a path.
The two old streams of chart maxima must agree on packet hashes at all
nine nodes, and both sets of individual prices must refer to those same
hashes. The three old files are pinned by [the transfer
certificate](audit_transfer.json). Recompute the cut, prefix and clock
commitments, then read and check the dimensions, integer types and
SHA-256 of every distinct active packet. The historical commitment also
includes 800 unused prefix files whose hashes enter only that identity.

## Direct raw checks

One column and an additive term admit inexpensive direct verification
during the packet reread. Write \(z=2y-1\). Multiplying the cosine
expansion of \(T'_j=jU_{j-1}\) by \(1+z\) gives, for \(j>0\),
\[
 (1+z)T'_j=j\left(T_j+2\sum_{r=1}^{j-1}T_r+1\right).
\]
Thus for each time row, with omitted coefficients zero, the coefficient
of \(T_i\) in \((yk)_y-l\) is
\[
 (i+1)k_i-l_i+(2-\mathbf1_{i=0})\sum_{j>i}j k_j.
\]
A descending suffix sum obtains the exact coefficient mass. Its value
times \(2^{-104}\) must equal the new \(K\) price. For \(G\), compute the
alternating radial sum of each metric row, subtract \(2^{104}\) at
time power zero, take absolute values and sum. Require the new \(G\)
price to cover at least this scaled axis cost.

## Dominance in both transfers

At each occurrence \(i\) and component \(r\), let \(u_{ir}\) be the
new bound, and \(v_{ir}\) the earlier alternative bound. The primary
stream provides only chart maxima \(p_r\). Require
\[
 0\le u_{ir}\le v_{ir},\qquad
 \max_i u_{ir}\le \max_i v_{ir}=a_r\le p_r
\]
with equality throughout the linear \(K\) comparisons. Here \(a_r\)
is the actual stored alternative maximum. These are rational comparisons
before report rounding. They cover 431,928 individual comparisons and
47,992 maxima per stream. Because the inputs, clocks and geometry
agree, the interpolation remainders, jumps and divisors in the
continuous calculation are unchanged. The residual contribution of a
nodal maximum has a positive prefactor in each column.

On the first three cut charts the scalar estimate needs more information.
Check each \(M\) value against the alternative and the primary
individual bounds in the transfer certificate. Record both differences
from the new bound. The normalized slope uses
\(\max_{i>0}8v_{iM}/i\), and the unscaled term uses \(v_{0M}\).
Both operations preserve componentwise order. A comparison of nine-node
maxima alone would miss an underpayment in this part of the calculation.
