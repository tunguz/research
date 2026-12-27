# Audit of the nonlinear family and the two interiors

[Additional checks](audit_nonlinear.py) · [Regression tests](../../../tests/test_reduced_audit_nonlinear.py)

The saved summaries do not establish equality of all the intermediate
arrays in the early comparisons. A single instrumented run for each
path now checks those connections directly. All three passed. I found
no violated inequality for the stipulated family. The result remains
conditional on the upstream source and continuum estimates and the
numerical validity of the inherited enclosures identified below.

## Findings and their significance

**Missing recorded joins, resolved for these inputs.** The separate
[integer transport](transport_kernel.py) and
[tangent trajectory](dual_kernel_trajectory.py) runs agree on the
output of the dual path. In isolation this authenticates seven field
maxima per slab and channel, which cannot identify every spatial input
to the differentiated comparison. Similarly the shape force digest
covers the additive force. It omits the two jump prices and the
displacement returned alongside it. The positive cut's input digest
includes the row of general prices. The initial launch and three
separately divided prices are formed outside that row. The new audit
tests the values where they enter the comparison.

| Path | Additional check at consumption | Result |
|---|---|---|
| Dual | Match both arrays of 512 values in each accepted tube to the corresponding rows of the pinned full trajectory, with the integer guard active | 258 of 258 equal |
| Forced shape | Recompute the high-precision product inequalities on the live force, both jump prices and displacement, from the five authenticated nodes each slab | 129 of 129 passed, displacement less than \(4.764154\,10^{-5}\) |
| Positive scaled cut | Hash the actual \(2\times 2\times4096\) launch array and first three divided rows in the [launch check](ray_start.py) format. Check all subsequent scalar jump splits | Matched the archived digest and all remaining 126 rows |

The runs also match the ordered matrix, field, force, input and output
digests and counts in the transport record. They reuse the existing
integer guard and product inequalities. They check composition without
a third implementation of the local Jacobian. The reflected cut already
has a live launch check in [the negative sweep](negative_family_sweep.py).

**Legacy dependencies, bounded independently.** The old duration ball
in the graph calculation is narrow enough that comparing binary64
midpoints would lose the relevant evidence. I compared the printed
ball endpoints as exact rational decimals. The independently enclosed
duration lies strictly inside the old ball with clearance greater than
\(2.10\,10^{-38}\). The [source launch](source_proof.json) also bounds
the base wave error by \(2\,10^{-39}\) and the slope error by
\(10^{-22}\) directly. This supplies the tangent initial derivative
premise independently of the third derivative imported in
[the trajectory launcher](dual_kernel_trajectory.py). The older files
and some log digests remain operational inputs to the production code.

**Numerical conventions.** Positive launch budgets are decimal
strings. Negative budgets include JSON numbers. The audit demands
slack against the smaller of the round-trip decimal and exact binary64
interpretations in the latter case. It checks the rational maximum of
both polygon endpoints in each origin cell against the actual initial
guard value, including \(41\,10^{-14}\) in the weighted error and
\(2\,10^{-39}\) in the physical launch. This covered all 96,256
positive and 28,672 negative origin entries. The largest error fractions
of the respective budgets are below .900294 and .974597. Both covers
have closed, matching endpoints, from \(7/32\) to 22 and from \(15/64\)
to 24.

## A second enclosure at the negative weak cut

I recomputed the negative terminal data from 126 raw nodal packets
and 112 authenticated transport tubes. The new route works at the
exact right face of the last slab and bypasses the old interval range
solver, weak wave caps, terminal traces and terminal boundary kernel
for this calculation. It still needs the verified comparison to
establish that each tube contains the actual error. The node and tube
digests are matched against the [negative core ledger](negative_core_ledger.json.gz).

Sum the time monomials at \(+1\). For phase \(\alpha=(k+s)/8\),
\(0\le s\le1\), the degree-eight cardinal at node \(j/8\) has
Bernstein control value \(i\)
\[
 \binom8i^{-1}[z^i]\prod_{m\ne j}
 \frac{k-m+(k+1-m)z}{j-m}.
\]
This follows by substituting \(s=z/(1+z)\) and multiplying by
\((1+z)^8\). Multiplication of the integer coefficient matrix by
these rational controls encloses the full phase interval by convexity.
Each eighth uses the tube for precisely that eighth.

Evaluate the shifted Chebyshev basis at 1,025 dyadic endpoints on
a \(2^{-64}\) lattice, flooring each recurrence. The first two modes
are exact. A recurrence defect propagates by the Chebyshev polynomial
of the second kind with absolute bound \(j+1\) at degree \(j\).
Thus mode \(i\) costs at most \(i(i-1)/2\) lattice units. Twice using
the Chebyshev derivative coefficient sum bound gives
\(\|\partial_y^2 T_i(2y-1)\|_\infty\le4i^4\). Linear interpolation
on a cell of width \(1/N\) therefore adds \(i^4/(2N^2)\), exactly
representable on this lattice for \(N=1024\). The sum of both charges
weighted by absolute controls bounds each field everywhere on that
closed cell. Multiplication and the subsequent comparisons use integers
or rational numbers.

Write \(l_i,h_i\) for the density bounds on cell \(i\), and \(m_i\)
for the absolute scalar bound. Let \(z,d\) be the maximum transported
log-density and scalar errors over the whole tile. With all \(l_i>0\)
and \(z<.001\), use
\[
 L_i^-=l_i(1-z),\quad L_i^+=h_i/(1-z),\quad
 A_i=(m_i+d)/(L_i^-)^2,\qquad E^\pm=N^{-1}\sum_i L_i^\pm.
\]
The exponential comparison follows from \(1-z\le e^{-z}\).
The maximum of \(E^+ A_i\) bounds the normalized wave.
The maximum of \(A_i N^{-1}\sum_{j\le i}L_j^+\) bounds
\(|Q|=|rh_r|\), including the whole radial interval. Finally
\(\tau=(120+4n_{\rm suffix})/500\), so the degree 27 and 28 Taylor
polynomials for \(e^{-\tau}\) give lower and upper bounds, respectively,
by the sign of the remainder. Multiplying these by \(E^-,E^+\)
gives the physical radius bounds.

| Quantity | Strict bound rechecked here |
|---|---|
| \(R_w/R_c\) | \(.010589<R_w/R_c<.048645\) |
| \(\sup \lvert w\rvert\) | \(<.79019\) |
| \(\sup \lvert Q\rvert\) | \(<.10794\) |
| Wave after a further radius reduction by 32 | \(<.040653\) |

For the last line the comparison \(z'=-z+z^3\) in
[the negative core proof](negative_core.md) gives the squared bound
\(m^2/(1024-1023m^2)\) with initial bound \(m\). I checked this
comparison rationally. The common bound below \(4/5\) also permits
extension to a slightly larger compatible cone at each weak cut. A
larger cone with bounded physical \(h_r\) has bounded radial speed
derivative, so Grönwall preserves a positive separation of the
generators until the old vertex. A collar for each solution suffices.

## Analytic interfaces reviewed

* The explicit onset in [the early argument](window_core.md) needs
  the inner spectral contour, both gauge eigenlines, true-phase
  identification and the controlled forcing estimates. The qualitative
  small-trajectory assertion alone cannot give that onset. In the
  displayed low and high estimates the new input enters as \(g+a\),
  while the observation still bounds \(g\), giving \(\|g+a\|\le4\|a\|\).
  The pulse argument uses the phase shift before taking powers of
  the true return. The apparent dependence on later returns for the
  unit source is resolved by the separate [unit source comparison](window_source.py),
  which starts at zero.
* The [reset and physical cut](family_proof.md) require a joint
  perturbed log-density and scalar comparison at a common label time.
  Only the perturbation price scales with \(K\) in the improved
  recurrence of [the last returns](window_exterior.md). The guards
  \(K|t|\le b\) and \(Kt^2\le b^2\) preserve the original clock and
  state domains. The radius-dependent target enters the differential.
  Freezing its secant with respect to the proposal clock cancels
  the change between the two evaluation times. Each predecessor
  calculation prices the same solution at that crossing. Taking the
  cheaper of two successful bounds on a group preserves that trajectory.
* The positive [wave transfer](wave_proof.md) requires the accepted
  polynomial patch sequence, with restriction and jump at a split.
  It would be invalid to assert the same algebraic allowance on
  superseded coarse tails. Comparing the signed constraints on the
  full segment, retaining the damping on the scalar alone and rejecting
  an adaptive attempt without changing its incoming state are essential
  to the first-contact proof. The conversion at fixed \(X=R/E\)
  has moving-limit terms
  \((w-n)\dot E/E-w\dot R/R\). The ordered prefix and suffix charges
  in [the converter](null_kernel.cpp) retain these terms. Only the
  annular bins divide by \(R^2\) away from the first radial cell.
* The positive [trapping sweep](trapping_proof.py) uses \(J=rr_v\) and
  \(\mathcal H=-rr_z\). Its right sides stay regular at \(J=0\).
  The enclosed signs \(J_z<0,\ \mathcal H>0\) imply a unique preceding
  zero on the tracked generator and \(r_A>r_{\rm stop}\). The time,
  radius and scale must belong to the same closed leaf before taking
  a minimum. A lower bound on final Bondi mass additionally uses
  earlier escaping cuts of the global development.

## Reproduction and limits

Run these commands from the repository root. The flags select disjoint
checks and omitting them runs all three. The negative check requires
the raw last slabs under tmp/stage4-negative, the nodal index
tmp/reduced-negative-core/residual.ndjson and the final suffix arrays
under tmp/reduced-negative-core. The early check requires the same
proposal trees, logs and native toolchain as the [early kernel
replays](kernels.md). It writes its extra streams in a temporary directory.

~~~sh
p=output/verification/reduced
.venv/bin/python -B "$p/audit_nonlinear.py" --seams-only
.venv/bin/python -B "$p/audit_nonlinear.py" --negative-only
.venv/bin/python -B "$p/audit_nonlinear.py" --early-only
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_audit_nonlinear.py
~~~

This supplemental audit did not repeat the complete positive and
negative transport histories, all raw residual products, the full
annular sweep, or either exterior integration. The new calculations
test the early joins, the complete phase cover at launch and the
negative terminal conversion. Findings about the other steps above
come from reviewing the equations, checker logic and recorded
evidence. The local proof uses compatibility and uniqueness of the
same smooth characteristic solution, exact arithmetic in Python and
FLINT, Arb inclusion, the stated binary64 model for inherited numerical
comparisons, and SHA-256 to identify data across runs.
