# Numerical comparisons in the reduced proof

**16 December 2026. Conditional.** [Combined inventory](kernels.json) ·
[Join checker](kernels.py) · [Original result](report.json) ·
[Reproduction](#reproduction)

The reduced proof needs two different numerical implications. For the
local result, a finite count must survive coupling to the high modes.
For the positive mass law, the transported error must stay within a
region where the derivative bounds apply, all the way to a strict
crossing. We checked these implications separately. The count plays
no role in the positive trapping calculation. The [explicit parameter
interval](window_core.md) separately uses the inner contour and a
forced resolvent estimate before the finite-amplitude calculation.

## Results

| Comparison | Independent calculation | Outcome |
|---|---|---|
| [Time fit and finite evolution](spectral_kernel.md) | Integer reconstruction of the fit at 4,097 nodes, 2,048 Arb panels, contour increments on 256 arcs | Finite winding within .000081 of 78. Exterior rank 3 at radius .9. Coupling cost below .822788. All six forward bounds hold. |
| [Tangent launch](dual_kernel.md) | Exact ranges, constrained fields, forcing, two trajectories, radial gains and derivative propagation | 396,288 radial entries, 924,672 error entries, 516 derivative jumps, 516 scalar updates and eight terminal bounds |
| [Small return](shape_kernel.md) | Independent field intervals around the exact zero member. [Quadratic forcing](range_kernel.md#quadratic-forcing-at-the-earlier-small-return) by high-precision product differences | 8,454,144 constrained boxes shared by the two consumers and 264,192 distinct forcing entries |
| [Cut and clocks](range_kernel.md) | Whole-polynomial enclosures on every closed cell, reconstructed radial equations and forcing | 525,041,664 polynomial intervals and 601,456,640 constrained intervals across 288 streams |
| [Signed matrices](jacobian_kernel.md) | Alternative downward arithmetic against guarded upward production, every entry including noncausal zeros | 148,517 calls in 291 streams. All 163,847,340,032 entries checked, including 82,078,393,344 causal entries |
| [Propagation](#integer-verification-of-transport) | Integer checks on nonnegative binary64 operands, rational time bounds, all restart and incidence checks | 156,968,960 source rows, 168,311,128,064 product positions, 536,401,920 moment cells, 627,083,264 endpoint inequalities |
| [Final trapping](null_kernel.md) | Rebuild the fixed-radius map, core and null propagation in two rounding models on the same partition | Both certify 863 leaves, 377,198 steps and 966,991,214 strict inclusions each. Every stopping \(J<-3.82\,10^{-6}\) |
| [Machine arithmetic](machine_kernel.md) | Exact rational or Arb oracles, three native kernels at three optimization levels, four caller modes | 47,520 scalar and 248,292 native interval comparisons plus 31,437 Python interval checks |

Inserting **each** reconstructed crossing record in the original mass
conversion recovers the same \(R_{\rm marginal}/R_n\ge .00043\) and
\(M_{\rm final}/R_n\ge .000215\) inputs. All other mass outputs match
the [parent report](report.json). This is still a result for sufficiently
small positive parameters in the specified spherical family.

## How the checks connect

The [previous proof](README.md) supplies the chart geometry, residual
inequalities, launch budgets, comparisons in the continuum and exterior
conversion. Here a fresh capture and a distinct instrumented transport
run used the same ordered binary64 field and matrix streams. SHA-256
comparisons at **each** stream join those computations. For the cut and
clock paths the checks also join the actual additive forcing, radius,
algebraic allowance, minimum density and full price row. Two trailing
prefix diagnostics are included for byte identity and enter no inequality.
The first three cut slabs have separately divided scalar prices.

The tangent and quadratic sources are checked at their own scales.
The homogeneous weight has no additive forcing. All 47 prefix endpoints
are passed to their corresponding suffixes. The terminal array is the
componentwise maximum over accepted substeps of the last slab. Each
of the 240 resulting arrays agrees exactly with the signed errors in
the [last faces](last_faces.json.gz). The independent null solvers use
only the partition indices from the old terminal calculation. The join
rechecks both coverage and inequalities from the new rows.

The counts distinguish calls from channel updates. One tangent matrix
serves two comparisons, and one cut matrix serves three. The 344 rejected
clock widths enter the arithmetic audit and never advance the solution.
Consequently \(148517+129+2\cdot516-344=149334\) channel updates were
accepted. There are 41,361 charged launch or restart updates. A hash
proves agreement of byte streams subject to collision resistance.
It cannot replace a fresh evaluation of the inequalities.

## Integer verification of transport

[Driver](transport_kernel.py) · [Integer arithmetic](transport_kernel.cpp) ·
[Run record](transport_kernel.json) · [Controls](../../../tests/test_reduced_transport_kernel.py)

The actual comparison proposes initial data, a trial tube, a source
upper bound and an endpoint. The driver observes the **last** gain
evaluation for that tube, checks that it uses the constructed matrix,
and verifies the inequalities below. The number and quality of earlier
iterations seeking a tube are irrelevant to validity.

### Product and sum budgets

For a nonnegative finite binary64 value \(a=m_a2^{e_a-1075}\), use its
integer significand and biased exponent, setting \(e_a=1\) for
subnormals and omitting the hidden bit there. Identify the two signed
zeros. For the candidate upper bound \(h\), use units \(2^{e_h-1127}\).
Its initial integer budget is \(m_h 2^{52}\). Deduct
\[
  \left\lceil \frac{m_a m_b}{2^{e_h+1023-e_a-e_b}}\right\rceil
\]
for every product and treat an additive force as a product with one.
A surviving nonnegative budget proves the row inequality. Requiring a
positive remainder proves strict inclusion. This can reject an extremely
tight valid candidate, so the check is one-sided. Products have at most
106 bits. Large right shifts of a positive product cost one unit. A
left shift is permitted only after comparing against the available
budget shifted right. All arithmetic fits in unsigned 128 bits. The
certificate for these rows needs no assumption about BLAS summation,
intermediate precision or parallel reduction order.

The positive moments use the same bit representation. Accumulate the
integer-weighted prefix with 24 more fraction bits relative to its
largest exponent, rounding every right shift up. At \(i\) the total
weight is \(i^{j+1}\le 2^{42}\) for \(j\le2,\ i\le2^{14}\).
This bounds the exact scaled sum by \(2^{119}\) before the small
rounding charges, and the scaled comparison by \(3\cdot2^{119}\).
The prefix is compared against **both** adjacent claimed upper bounds
after multiplying by \((j+1)i^{j+1}\). The axis equals the first mean.
Monotonicity between edges is proved in [the field check](range_kernel.md).

### Incidences and propagation

For rational elapsed time \(0\le t\le3\), bracket \(e^{-t/8}\) between
the alternating sums through orders 27 and 28, using floor and ceiling
on a \(2^{-112}\) lattice. Terms decrease and all lower sums used for
squaring are positive. Square the interval three times. Round the two
extremes of the full elapsed-time window out to a \(2^{-50}\) lattice.
The backward foot \(1-(1-y)e^{-t}\) increases in both variables.
Hence on cell \([i/n,(i+1)/n]\) the possible origin cells on the
\(m\)-grid run from
\[
 m-1-\lfloor a(m-im/n)\rfloor
 \quad\text{through}\quad
 m-\lceil b(m-(i+1)m/n)\rceil ,
\]
clipped at the physical ends. Here \(a\) is the upper decay at the
earliest time and \(b\) the lower decay at the latest. This includes
both cells at exact internal contacts. The actual grids have
\(n\mid m,\ m\le4096\), so all lattice products fit signed 64 bits.
The suffixes start at \(12/25\) and use the rational speed extremes
of the relevant phase bin. This check is independent of the floating
stencil used in the original proposal.

For a fixed origin gather the maximum source \(g\) over all incident
cells in the strip. For each incidence, and for each component with
previous endpoint \(v\), verify
\[
 v+h_+g<\mathrm{tube}.
\]
At the next endpoint require domination of \(v+h_+g\) for log density
and \(e^{-h_-}v+(1-e^{-h_+})g\) for the damped scalar. All coefficients
are rounded up and compared back to rational bounds. For the moving
tangent grid use the entire backward sweep for the sources and initial
tube bounds, then only the full-time backward foot for the initial term
of the endpoint. These inequalities implement first-exit comparison
for the [signed equations](signed_transfer.md).

A clock restart with density jump \(d_l\), minimum proposal density
\(\ell>d_l\) and scalar jump \(d_m\) must pay
\(d_l/(\ell-d_l),d_m\). This follows by integrating \(1/x\) over
the possible density change. The polygon maximum on an origin cell
is the larger rational endpoint value since the knots align. The
initial additive allowance is \(2\,10^{-39}\) on the physical prefixes.
The early comparisons have separate initialization and jump formulas.
The cut launch denominator subtracts the maximum total of both density
errors before dividing either column. The tangent denominator includes
the entire tangent radius. The quadratic column uses the independently
checked normalized prices. Every retry must retain its incoming state
and force. Only an accepted strip contributes to the terminal maximum.

## Reproduction

Run at the repository root. The first command authenticates and joins
saved records, including both null ledgers, without replaying their
intermediate calculations.

~~~sh
.venv/bin/python -B output/verification/reduced/kernels.py
~~~

The following commands run numerical checks afresh. The spectral step
here starts at the two compressed weighted matrix tuples. See
[full panel regeneration](spectral_kernel.md#scope-and-replay) for the
longer command from source samples. For a run from raw proposals first
prepare the [residual inputs](replay.md), including the exact ray
ledger. Set the ledger path below if it differs. The Jacobian capture
needs about 10 GiB of scratch space, then supplies the field streams
to the range and shape checkers. Avoid concurrent writers to these
scratch directories.

~~~sh
set -e
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=.venv/bin/python
d=output/verification/reduced
$py -B "$d/machine_kernel.py"
$py -B "$d/spectral_kernel_time.py" --workers 6
$py -B "$d/spectral_kernel.py" --workers 6
$py -B "$d/jacobian_kernel.py" --workers 8
$py -B "$d/dual_kernel.py" --workers 8
$py -B "$d/dual_kernel_trajectory.py" --workers 8
$py -B "$d/shape_kernel.py" --workers 2
$py -B "$d/forcing_kernel.py" --workers 8
$py -B "$d/transport_kernel.py" --workers 8
$py -B "$d/range_kernel.py" --workers 8 --ledger tmp/reduced-rays/nodes.ndjson
$py -B "$d/null_kernel.py" --workers 8 --backend both
$py -B -m pytest -q -p no:cacheprovider tests/test_reduced*.py
~~~

By default these individual commands leave the JSON reports in place.
To replace reports with new results use the individual write options,
then run the join again. The aggregate write option builds an inventory
from reports already on disk. Its digest is pinned separately. A change
of compiler or arithmetic may change a byte digest even when the new
inequalities pass. Inspect changed numerical results before repinning.
The recorded runs used multiple worker pools for separate passes. In
particular the final transport and range reports were assembled from
all completed per-stream checks after matching the ordered stream sets.

## Remaining hypotheses

* The separate [source reconstruction](source_proof.md) now supplies
  the spatial enclosures, strip bounds, whole and high-input estimates,
  signed trial and phase data used in the [finite comparison](spectral_kernel.md).
  The separate [RT proof](rt_proof.md) supplies the background and analytic error bound.
  The [continuum argument](continuum_proof.md) covers the gauge identities,
  regularity and moving-label graph for the local return.
* The [Stage 4 proof](mass_proof.md) supplies the finite-amplitude
  comparison, the core and annular continuation and a separate
  exterior argument. The analytic implications require mathematical
  review. The [negative transfer](negative_family.md) and
  [interior replay](negative_core.md) use these arithmetic kernels
  in separate signed calculations. Their combined implication is
  checked in the [two-sided threshold proof](threshold_proof.md).
* The arithmetic model assumes the stated Python integer and conversion
  semantics, FLINT and Arb enclosures, finite domains, strict IEEE 754
  binary64 including subnormals and a compiler honoring dynamic rounding.
  The tests exercise these assumptions on this host. In particular a
  signed kernel can set sticky exception flags even though it restores
  the rounding direction. The checks require valid inputs and explicit
  inequalities regardless of the exception flags.
  The two null implementations share equations and the same partition.
