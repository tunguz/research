# Transferring the fresh bounds to the earlier spectral calculation

[Sample comparison](compare_samples.py) · [Result](transfer.json) ·
[Block comparison](compare_blocks.py) · [All 256 results](block_transfer.json)

The comparison is a separate, optional last step. The new computation
needs only the raw RT input. For the transfer, the earlier files are
arbitrary binary proposals identified by the SHA-256 digests in the
[spatial](../spectral-independent/spatial.json),
[temporal](../spectral-independent/temporal.json) and
[block](../spectral-independent/blocks.json) records.
No earlier interval routine or stored error estimate is trusted.
The mathematical normalization, projection, phase and endpoint
conventions are the ones in the [spectral argument](../spectral-independent/continuum.md).

## Spatial and temporal proposals

Let \(X_i\) be a newly computed matrix and \(Y_i\) a previous matrix.
For each of the 21,316,608 entries check equality or decode both
binary64 ratios on the exact lattice of step \(1/V=2^{-368}\).
Compute the integer sum of squares of their differences in these units
and take an upward integer square root. If the result at knot \(i\)
is \(s_i\) and the new certified Hilbert–Schmidt error is \(a_i\),
then the old error there is at most \(a_i+s_i/V\). Both matrices are
extended by zeros, so this includes all output modes. There were seven
unequal low entries and 7,805,060 unequal high entries. Small nonzero
coefficients can change by many units of their own binary spacing.
The maximum norm distance is below \(9.861\cdot10^{-32}\). The
maximum of the **paired** bounds is at knot 777 and is below
\(3.038150098874776313\cdot10^{-15}\), within the earlier exact
ceiling \(3.038150098874776316568\cdot10^{-15}\).
This comparison is optional because the new temporal proof already
used its own samples.

The actual piecewise quintic is byte-identical. Consequently both
finite calculations use exactly the same time-dependent matrix
after dilation, with the same true scale. The independent uniform
bounds for the three input bands are each strictly smaller than the
corresponding numerical input to the earlier spectral argument. The
check in [verify.py](verify.py) uses the full rational comparisons.

## What a Gram box must contain

The old binary is ordered by eight-panel block. Each block contains
six row-major \(81\times81\) matrices in order
\(F,O_1,O_2,O_3,C_I,C_e\), followed by the six causal squared costs
in observation-major order with controls \(I,e\). An entry is a signed
18-byte little-endian center and unsigned 8-byte little-endian radius
in units of \(2^{-128}\). Convert both to units \(2^{-192}\) by a
64-bit left shift. The [new solver](gram/README.md) directly encloses
the **true** matrices at that finer scale.

Write \([a_{ij},b_{ij}]\) for a fresh interval and
\([l_{ij},h_{ij}]\) for the corresponding old proposal. For transitions
require inclusion entry by entry. For causal costs require the old
upper endpoint to dominate the new certified upper bound. These are
one-sided estimates on squared norms. All 1,679,616 transition
comparisons and all 1,536 causal comparisons pass. The minimum margins
exceed \(2.94\cdot10^{-38}\) and \(1.072\cdot10^{-6}\), respectively.

For a Gram \(K\), the downstream proof needs the existence of
**one** matrix \(\widehat K\succeq K\) in the box. It uses this same
matrix wherever that block and channel occur. A box intended to enclose
an upper Gram may exclude the true Gram. This matters here. For
the three observation Grams and bulk control Gram in each block the
true enclosure fits directly. For the trace control, 6,941 of the
entrywise inclusion tests fail across the 256 blocks. Certifying an
upper Gram requires an additional argument.

Seek \(\widehat K=K+2^{-192}D\) with an integer symmetric
\(D\succeq0\). Valid shifts for each entry form the closed interval
\[
 I_{ij}=[l_{ij}-a_{ij},\ h_{ij}-b_{ij}].
\]
Take the largest permitted diagonal entry. For \(i<j\) choose the
point of \(I_{ij}\cap I_{ji}\) nearest zero and use it at both
positions. Verify all memberships again. In **every** trace-control
case the resulting matrix satisfies
\[
 D_{ii}\ge\sum_{j\ne i}|D_{ij}|.
\]
Thus \(v^*Dv\ge0\) for every complex \(v\), by the inequality
\(2|v_i v_j|\le |v_i|^2+|v_j|^2\). This proves simultaneous inclusion
and domination by exact integer arithmetic. No eigenvalue tolerance is
needed. The implementation also has an exact positive-pivot test for
a nondominant candidate. That branch was unused for these data.
The records bind each correction by hashing a zero marker for an
unshifted Gram or a one marker and the signed 26-byte row-major shifts
for a translated Gram, in the five channel positions.

For clarity about the downstream use, each off-diagonal or coupled
rectangle with middle matrix \(A\) contributes
\(\operatorname{tr}(OACA^*)\). Replacing either positive factor by
a larger one increases this quantity since the trace of a product
of two positive matrices is nonnegative. Use the replacements on
the full squared norm **before** distributing any signed cross term.
Both nonnegative damping rates decrease the block quadratic forms
and the direct causal costs. This supplies simultaneous witnesses
for both weights without requiring arbitrary choices from the boxes
to be symmetric or positive. The [finite gain argument](../spectral-independent/finite.md)
beyond these inputs is a separate step.
