# Independent controls on positive proposals

[Control program](test_proposals.py) · [Group construction](atlas.py) ·
[Nodal calculation](nodes.cpp) · [Phase prices](prices.py) ·
[Spatial and temporal ranges](fields.cpp)

The controls read the raw positive node files and selected outputs of
the fresh reconstruction. They use Python integers and rational numbers
and import no verifier module. They also run the compiled nodal program
on synthetic packets. The controls are a check on arithmetic, indexing
and interfaces. Continuum inclusion still requires the whole sweep and
its mathematical justification.

## Reproduction

Run from the repository root after the three proposal steps have
created **products**, **ranges** and **prices.json** under a work
directory.

~~~sh
.venv/bin/python -E -B -S review/positive-reconstruction/test_proposals.py \
    --work tmp/positive-reconstruction --raw tmp
~~~

The script treats binary64 endpoints as exact dyadics. It refuses a
partial price file by default. The explicit **--pilot** mode uses
**pilot.json** and checks the price rows available through the first
split. A pilot is insufficient for a full verification.

## Atlas and field indices

Generate the 47 closed group intervals anew, starting from \(7/32\)
and increasing toward 22. Compare them in reverse order with the
atlas. Each of the nine full-node directories must cover the entire
suffix. Each of the eight intervening node directories must contain
precisely the declared final sequence if the group splits.

The speed proposal can be checked twice in label time. At the axis
the exact transport identity gives
\[
 \frac{1000}{\beta}\partial_z L=\partial_y L
 \qquad (z\text{ the slab coordinate}).
\]
At \(z=-1\), evaluate both derivatives from each first and last
packet and require the quotient \(1000L_z/L_y\) to agree with
the assigned affine speed to \(10^{-18}\). This gives 998 jet
checks. The quotient is a diagnostic for these approximate proposals.
The actual proof takes the dyadic speed as a definition and charges
the transport defect with that speed. The ordered list of the 575
terminal packet identities reproduces the
[trapping identity](../trapping-independent/terminal.md), including
the rational speeds.

For every group prefix and suffix bin derive the exact interval of
the raw phase coordinate independently. In particular, on either
half of a split, subtract the offset after doubling the group
coordinate. Check both bounds of every interval, then match the
nine source names, target, substep interval and rational restriction
to the field plan. All 6,727 plan entries, 46,572 path-slab
assignments and 335 binary file sizes are checked.

## Bernstein and nodal controls

The cardinal polynomial on the ordinal grid \(j=0,\ldots,8\)
is computed by Newton forward differences,
\[
 \ell_j(t)=\sum_{r=j}^8 (-1)^{r-j}{r\choose j}{t\choose r}.
\]
On \(t=8u\), convert to Bernstein ordinates using
\(u^j\mapsto {i\choose j}/{8\choose j}\). For alias order \(k\),
the degree-\(k\) ordinates of \((2u-1)^k\) are
\((-1)^{k-i}\). Elevate the degree-eight interpolant with
\[
 B_{i,k}=\sum_j B_{j,8}
    {8\choose j}{k-8\choose i-j}/{k\choose i}.
\]
Subtract before taking absolute values. Midpoint de Casteljau splits
are exact integer additions with a common power-of-two denominator.
This independently bounds the Lebesgue constant at depth seven and
all 57 alias factors at depth six. For every \(9\le k\le65\),
the computed supremum of the absolute ordinates is below or equal to
the charged amount with less than \(2^{-72}\) excess.

For the 25 synthetic nodal tests, convert shifted Chebyshev coefficients
to ordinary powers of \(y\). Multiply sparse bivariate polynomials
over the rationals and form the residuals there. Convert back using
\[
 y^k=\sum_{j=0}^k(2-\mathbf1_{j=0})4^{-k}
                   {2k\choose k+j} T_j(2y-1).
\]
This computes the unrounded coefficient norm, including the factors
of \(1/2\) for the two integrated quadratic rows. Each of the seven
reported charges must dominate its exact counterpart with excess
below \(2^{-92}\). The tests include negative products and multipliers,
exact cancellations, small coefficients near the rounding threshold
and a speed with numerator \(2^{30}-1\) and denominator \(2^{28}\).

## Stored ranges

For each selected stencil, build the restricted Bernstein ordinates
from Newton cardinal polynomials composed with the affine phase
restriction. For substep count \(s\) and radial cell count \(n\), the
curvature cost on each ordinate is
\[
 \sum_{k,j}|a_{kj}|\left(
 \frac{k(k-1)}{2s^2}+\frac{j^2(j^2-1)}{6n^2}\right).
\]
At each of the four space-time corners, evaluate that ordinate by exact
integer Chebyshev recurrence and ordinary time powers. Require the
stored interval to include the result widened by its own curvature
cost. Also evaluate the raw interpolant at a rational interior point
with local time, radius and phase fractions \(1/3,2/5,4/7\), and
compare to the weighted Bernstein evaluation there. These controls
cover 441 field cells on 21 stencils, including the axis, outer face,
both sides of a split and terminal cells.

## Seams and the affine clock

Across all 59,647 distinct nodal entries check the rational speed
against the independently reconstructed phase position. For every
occurrence in a stencil, require each recorded polynomial charge to fit
inside its corresponding total price after restoring the Lebesgue
factor and speed divisor. These 423,801 comparisons check a necessary
condition on the prices and do not by themselves bound interpolation
remainders.

Recompute all nine charges on 176 charts selected to include the first
and last slab of all three prefix fits, all 47 first suffix slabs,
the 19 pre-split slabs, the 38 initial half-slabs in phase and the 66
terminal patches. Use direct left and right traces, restricting the
preceding polynomial to the new nine nodes by the Newton formula.
At launch the reference is unit density and the corresponding raw
reflected cut wave.

For the seven polynomial rows, check the node bytes and exact speed.
Evaluate the radial derivative independently from
\(2jU_{j-1}(2y-1)\). At three time-radius points per node, including
the off-grid point \((z,y)=(-3/7,2/5)\), require all seven computed
residual magnitudes to fit the nodal charges. There are 4,752 such
probes, counting repeated node occurrences.

For the phase calculation, retain whole signed coefficient vectors
through the Newton transform. Sum their absolute coefficients only
after that transform, evaluating the axis first in the \(L(0)\) row.
Compute each product majorant by ordinary polynomial multiplication.
Multiply the transport products by the affine clock majorant, and add
the order-nine price of the advective term computed by differentiating
and then multiplying by the shifted coordinate. Apply the alias factors
through order 65 and divide the complete transport charge by the minimum
speed. Each of the nine recorded prices must round upward with excess
less than \(10^{-80}\). The probes of the true node calculations and
the recomputation of the phase charges check different implications.
The latter takes the fresh nodal bounds as its inputs.
