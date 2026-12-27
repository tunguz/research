# Independent reconstruction of the Stage 4 enclosures

**17 December 2026 · PASS_CONDITIONAL_STAGE_4_ENCLOSURES**  
[Certificate](certificate.json) · [Interface checker](verify.py) ·
[Rebuild driver](rebuild.py) · [Declared upstream files](dependencies.json)

This calculation verifies the numerical implications on the reduced
route in the [positive](../../paper/four_stage_audit/positive.tex) and
[two-sided](../../paper/four_stage_audit/global.tex) arguments. The actual
family reaches the required signed launches. Every closed positive phase
tile meets the trapping premises. Every closed negative tile satisfies
the boundary strips and reaches a weak core cut.

The numerical conclusion concerns the parameter interval
\([-3.39,3.11]\cdot10^{-90}\). For nonzero parameters the first
departure index is at least 44. Subject to the continuum arguments and
upstream results below, the positive branch has
\[
 r_A/R_n>.00340118,\qquad
 .02510 < M_{\rm final}/(R_0p^\gamma) < 542124.
\]
Here \(r_A\) is the first marginal radius on the chosen generator.
The lower bound uses its mass flux and the upper bound uses the refined
exterior launch allowances. On the negative branch the numerical
premise for dispersion is a regular complete cut with \(\sup|Q|\le.35\).
The zero member uses the RT core directly. All estimates refer to the
specified family and normalization.

## What was computed

| Piece | Coverage and verified bound |
|---|---|
| [Boundary and taper](boundary/README.md) | 1536 × 640 field cells, 32768 samples per half-period with analytic gap bounds, initial mass below .1522 |
| [Fresh integer residuals](flow/products.md) | 95,020 distinct inputs, 96,165 node occurrences, 673,155 charges, 10,685 charts |
| [Early shape](flow/shape.md) | 645 additional inputs, 4,515 charges, 129 slabs, corrected forcing below \(4.8\cdot10^{-8}t^2\) |
| [Actual family](window/README.md) | Both signs give \(E_{n-5}<.00734\), below the .015 reset premise |
| [Physical resets](reset/README.md) | All four predecessor steps and the final signed section, less than 73.4% of each propagated launch allowance |
| [Transport](flow/sweep.md) | 47 positive groups, 288 intervals, terminal errors below .000277 in \(\log L\) and .000262 in \(M\) |
| [Positive trapping](trapping/README.md) | 575 terminal inputs, 66 polynomial patches, 994 closed leaves, 2,745,951,153 accepted cell inclusions |
| [Negative branch](exterior/README.md) | 14 groups, 112 intervals, terminal core \(\sup|Q|<.109\), all eight edge strips, 3,391,488 exact contact ordinates |
| [Escaping cylinder and spacelike end](exterior/README.md) | Launch defect below .00031, energy below .00018, cylinder bound below .009279, end contraction below .171, 29 symbolic identities |

## How the pieces fit

1. The initial cone is the prescribed smooth taper on the physical
   rising turn. Use the independently checked gauge normalization
   \(|\eta-1|<1.12\cdot10^{-15}\). Put \(t_j=\eta p\mu^j\).
   Choose the first \(n\) with \(|t_n|\ge U_\pm\), where
   \(U_+=.0003322\), \(U_-=.0003624\). The inequalities at index 43
   and positivity of \(\mu-1\) apply to the full continuous parameter
   window, including arbitrarily small nonzero parameters.
2. At each earlier return the signed wave is compared to the rising
   background plus the growing variation and a quadratic profile.
   The [base response](flow/base.json) is a uniform derivative bound
   around the true ray. The [corrected response](flow/small.json)
   vanishes through first order. The transient estimate and sixteen
   small returns in [the window proof](window/README.md) give the
   [seed and matched boundary bounds](window/certificate.json).
   Using an absolute residual here without the low-order correction
   would lose control as \(p\) tends to zero.
3. Starting at \(n-5\), the [predecessor](flow/predecessor.json)
   and [signed](flow/cut_positive.json) [cut](flow/cut_negative.json)
   responses price full physical sections. At the cut \(n-1\) use
   \(x=|t_{n-1}|/.0000151\) and its reflected sign. Its closed cover
   is \([7/32,22]\) or \([15/64,24]\). The
   [computed launch errors](reset/transfer.json) are compared
   component by component to the [chosen budgets](flow/launches.json).
   Those budgets are proposals used for the expensive sweeps. Their
   adequacy is proved independently of the outcome of the sweeps.
4. The [atlas](trapping/atlas.json) fixes the positive clock and
   group endpoints from the raw faces. The [schedule](flow/nodes.py)
   uses the two signed cut families, three positive start charts, one
   negative start chart, and the positive and negative suffixes.
   A positive suffix splits into two degree-eight patches where
   half-index inputs occur. Prefixes may cover a larger closed interval
   than a particular suffix tile. In particular the first negative group
   is inside \([3/16,3/8]\). The
   [tile driver](flow/late.py) checks each containment and transition.
   Each group has a consecutive, complete set of closed bins. The first
   22 positive groups have four bins each, all others have eight.
   Both patches at a seam are covered, and the exact solution is unique.
5. The [range proof](flow/range.md) and [signed comparison](flow/sweep.md)
   transport each allowance. A failed trial inclusion only proposes a
   larger guard or finer time subdivision. A retry starts from the last
   accepted state. The [400 records](flow/paths.json) retain each
   terminal maximum. The optional diagnostic named “miss” concerns
   the negative exterior test, which is required on all negative
   trajectories. It is immaterial after the positive exterior launch.
   The [collector](flow/collect.py) rejects failed paths, omitted bins,
   duplicates and changed inputs. It checks that the physical reset and
   restart use the very same polynomial data as the residual proof.
6. For positive \(p\), matching to the RT trace is needed through
   \((n-4)T\). The boundary and window estimates give it on that
   history, allowing the complete exterior launch. The error pair
   at the later signed restart is strictly inside \((1/2000,1/2500)\)
   on every positive interval. The [trapping proof](trapping/README.md)
   supplies the first zero and a strict negative expansion on this
   generator. Its radius exceeds the .0028 premise of the exterior
   wedge. The [cylinder proof](exterior/README.md) then gives the
   escaping mass bound under the analytic continuation and limit
   hypotheses.
7. For negative \(p\), use the matched history, the full predecessor
   and signed cut tubes, then all negative trajectories. Test every
   closed strip touched by the boundary, with both signs permitted
   after reflection. The exterior contact comparison bounds the
   entire region outside the generator. The terminal core bound
   applies to all radial cells including the axis. This supplies the
   complete weak cone used in the dispersion argument. The initial
   taper and the independent end estimates supply the numerical
   premises of the spacelike construction.

## Independence and limits

The new implementation uses the published mathematical definitions
and the same untrusted polynomial witnesses. It independently rechecks
their accuracy. It does not duplicate the search that produced them.
The integer table of [weight knots](weight.json) was extracted as
literal data from the prescribed shape weight in
the repository. Its positivity, embedding costs, interpolation and
use in the reset inequalities are verified anew. No original Stage 4
executable, residual ledger, saved Jacobian, archived phase cover,
cold-run transcript or inherited error bound is used. In particular
the legacy incoming-null record implicated in the failed cold rebuild
is outside this proof. Its validity is unchanged by this work.

The [dependency list](dependencies.json) fixes the RT table, four
raw proposals, five independently written helpers and five earlier
independent reports. In addition the calculation uses 95,698 individual
proposal files under the repository's temporary data tree, including
33 cut templates. The current [flow receipt](flow/receipt.json)
commits to every node by hashing the table of decompressed data hashes,
step sizes, rational speeds and seven prices. It also pins the phase
and jump table, shape data, cut templates and all response columns.
GMP performs the packed integer products. The high-dimensional
transport and crossing enclosures use directed binary64 with explicit
checks. The earlier RT transformations, terminal compositions, some
exact matrix products and exterior calculations also use FLINT/Arb.
The implementation and its compiler, libraries and hardware remain
part of the trusted computing base.

The result assumes the Stage 1 RT solution with its weighted
\(2^{-277}\) correction, the independent [trial](../trial-independent/README.md),
[spectral](../spectral-independent/README.md) and
[section](../retention-independent/README.md) results, the geometric
identities and the analytic arguments connecting these bounds to the
spacetime. These include smooth continuation, gluing to the actual
exterior, the fixed-member limit and horizon argument, global dispersion,
and identification of the maximal Cauchy development. The numerical
checks do not formalize those arguments. This is a separate conditional
certificate for the reduced Stage 4 route. It leaves the released paper,
its receipt and the legacy cold-rebuild failure untouched.

## Reproduction

Use the repository root with the released raw proposals populated
under the four directories for stage4-late, stage4-clock,
stage4-negative and stage4-shape/lin in the temporary data tree.
Keep this review and its three earlier independent packages in place.
The recorded environment used CPython 3.12.16, python-flint 0.9.0,
FLINT 3.6.0, SymPy 1.14.0, Apple clang 21 on arm64, C++20 and GMP
with its C++ header. Parallel workers use POSIX fork. Set GMP_PREFIX
to the installation prefix containing include/gmpxx.h and lib/libgmp
if they are outside the default search paths.

~~~sh
w=review/escape-independent
.venv/bin/python -B -S "$w/verify.py"
.venv/bin/python -B -m pytest -q -p no:cacheprovider "$w"
.venv/bin/python -B "$w/rebuild.py" tmp/new-stage4-run --workers 16
~~~

The first command checks the saved claims, interfaces and digests.
The second runs the tests. Only the third repeats all numerical
calculations. Supply an unused scratch path. The driver builds the
integer products and phase extension from the proposals, recreates
each comparison and checks the stored reports. It then regenerates
the boundary, window, moving section, trapping leaves and exterior.
It never issues new certificates. A mismatch needs investigation,
including the arithmetic environment, before accepting a new result.

For a restricted file tree use the following command instead of the
ordinary rebuild. The temporary tree copies the package and the 15
declared dependencies. Each raw proposal has its own symbolic link.
No original checker is staged. This is a file-dependency test using
the installed interpreter and libraries.

~~~sh
.venv/bin/python -B "$w/isolate.py" --rebuild tmp/new-isolated-run --workers 16
~~~

Without the rebuild option, the isolation driver runs the receipt
check and the test suite. For a faster repeat of the later phases,
the ordinary driver accepts an optional --reuse-products directory
containing the three freshly generated integer streams from an
earlier independent run. Their hashes must match. It still recomputes
the continuum extension costs, all propagation and all downstream
calculations.
