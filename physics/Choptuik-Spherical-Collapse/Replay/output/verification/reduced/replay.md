# Reproducing the reduced proof

The [cross-stage audit](audit_whole.md) distinguishes report inspection,
producer replays and alternative derivations. In particular, the window
commands below leave upstream calculations as inputs. For a comparison
of whole rebuilt reports, [audit_rebuild.py](audit_rebuild.py) wraps
selected producers, including the RT, finite panel and source rebuilds.
Some individual producer commands check inequalities and print a fresh
result without comparing every field to the saved JSON.

## Spacelike data and the explicit interval

Run from the repository root. The [combined checker](spacelike_window.py)
recomputes the initial taper, the rational end contraction, 64 geometric
identities, the interval and reset arithmetic, and the scalar travel,
cylinder and mass inequalities. It inspects the signed threshold
comparison and authenticates the numerical reports for the larger grids.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
py=.venv/bin/python
p=output/verification/reduced
"$py" -B "$p/spacelike_window.py"
"$py" -B "$p/spacelike_window.py" --replay
"$py" -B -m pytest -q -p no:cacheprovider tests/test_reduced_spacelike*.py tests/test_reduced_window*.py
~~~

The second command additionally checks the simultaneous unit forcing
on 1,032 strips using the native transport verifier, rebuilds the
early section and both signed reset grids, and repeats the exterior
trial and 4,096-cell radial integration. It compares with the saved
record without overwriting it. The underlying arithmetic, source,
spectral, positive and negative records are inputs to this replay.
Use the sections below to rebuild those. The analytic and Cauchy
arguments are in the [window proof](spacelike_window.md).

## Two-sided global threshold

The [threshold argument](threshold_proof.md) joins both signs and
the critical member for one compact characteristic family. From
the repository root the short inspection reads the portable records
and ledgers. It checks both closed covers, the common normalization
and launches, all 126 post-launch edge digests, the repeated earlier
history and the scalar implications.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
py=.venv/bin/python
p=output/verification/reduced
"$py" -B "$p/threshold_proof.py"
"$py" -B -m pytest -q -p no:cacheprovider tests/test_reduced_{negative*,causal_proof,threshold_proof}.py
~~~

The following command also runs the upstream inspections, the signed
physical launch and reset estimates, the direct optical edge check,
the contact polynomials and the decay and causal identities. It uses
the shared early polynomial inputs for the launch. It keeps the
expensive matrix streams and whole-slab residuals in their saved form.

~~~sh
"$py" -B "$p/threshold_proof.py" --replay
~~~

For independent reconstruction of the negative streams, prepare the
integer proposals in `tmp/stage4-late` and `tmp/stage4-negative` and
the latter's `cut.json` using the
[negative proposal instructions](../../../plan/centre_cone/bondi_stage4_negative_cover.md#reproduction).
The common early trajectory and source inputs are described below.
Run the following without changing the archived reports.

~~~sh
"$py" -B "$p/negative_cut.py" --workers 6
"$py" -B "$p/negative_family.py" --rebuild
"$py" -B "$p/negative_core.py" --rebuild --workers 16
"$py" -B "$p/threshold_proof.py" --replay
~~~

The [cut](negative_cut.md) uses 1,161 nodal polynomials. The
[preceding transfer](negative_family.md) repeats the live three-channel
transport. The [reflected interior](negative_core.md) uses another
33,300 nodes and writes about 7.4 GiB of working streams under
`tmp/reduced-negative-core`. Its three passes may be run separately,
as specified in that proof. The [exterior](negative_exterior.md)
and [causal](causal_proof.md) calculations also run individually.
For the positive branch and shared upstream inputs use the sections
below. The stored summaries are comparisons against the indicated
prices, with the continuum arguments supplied in the linked proofs.

## Current positive mass proof

From the repository root, check the [new Stage 4 result](mass_proof.md)
with the first command. The second also inspects the upstream continuum
and numerical kernel proofs. The third includes regeneration of the
finite family, transport joins, annulus and exterior estimates.

~~~sh
.venv/bin/python -B output/verification/reduced/mass_proof.py
.venv/bin/python -B output/verification/reduced/mass_proof.py --upstream
.venv/bin/python -B output/verification/reduced/mass_proof.py --upstream --rebuild --workers 10
~~~

The rebuild needs the local shape and late polynomial proposals,
the nodal ledger at **tmp/reduced-rays/nodes.ndjson** and the signed
field captures in **tmp/reduced-jacobian-kernel**. On a fresh tree
prepare the raw inputs below, run the ray nodal and residual passes,
then the [numerical kernel replay](kernels.md#reproduction).
The [three early transports](mass_tubes.py) compile the integer
verifier in temporary storage. The remaining components have
standalone replays in [family](family_proof.md), [wave](wave_proof.md),
[trapping](trapping_proof.md) and [exterior](exterior_proof.md).
The original report and its runner below retain the earlier constants.

## Upstream calculations

For the independent [RT background and correction](rt_proof.md#replay),
run the following from the repository root. The full inverse replay
needs about 64 GB of available memory. Omit the final handoff flag
for a standalone proof using only the two dyadic reference inputs.

~~~sh
.venv/bin/python -B output/verification/reduced/rt_proof.py --rebuild --workers 28 --handoff
~~~

To check the [continuum and physical-section proof](continuum_proof.md#replay-and-limits)
run the following after the RT and source calculations. Omit the rebuild
flag for the shorter comparison using the saved first-turn rows.

~~~sh
.venv/bin/python -B output/verification/reduced/continuum_proof.py --rebuild --workers 10
~~~

For the later independent calculations see [numerical kernel
reproduction](kernels.md#reproduction). The separate command
`.venv/bin/python -B output/verification/reduced/kernels.py` checks the
saved kernel reports against each other and the original reduced result.
For the [independent spatial, high-mode, trial and phase checks](source_proof.md#replay)
run the following separate calculation. It also recomputes all contour
arcs using the new constants.

~~~sh
.venv/bin/python -B output/verification/reduced/source_proof.py --rebuild --workers 14
~~~

Use `--check` for a short inspection of the saved results or
`--half` for the standalone spatial proof with 512 knots.

Run at the repository root in the project environment with assertions
enabled. The [recorded calculation](report.json) used Python 3.12.16,
python-flint 0.9.0, NumPy 2.5.5 and Apple clang 21 on arm64 macOS.
The direct sweeps require the rounding checks in
[the native kernel](../../../plan/centre_cone/bondi_stage4_fast_null.cpp).
Save output in a fresh directory. The local scratch tree for this
calculation was `tmp/reduced-smoke-20261216`.

## Short runs

~~~sh
.venv/bin/python -B output/verification/reduced/verify.py --workers 8
.venv/bin/python -B output/verification/reduced/verify.py --workers 8 --mass-only
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced*.py
~~~

The first run checks the local and global implications. The second
omits the local count and graph. Both run all the terminal sweeps and
the new exterior and entropy calculations from signed numerical inputs.
Neither reads a saved success flag from the new JSON reports.
The short runs retain archived source, propagator, comparison and
transport inputs. In particular the short contour check uses the
finite transfer cost and three pairs of outward gains from the archive.
The [local record](local.json) used a fresh finite transfer.

The following individual checks are useful for diagnosing differences.

~~~sh
.venv/bin/python -B output/verification/reduced/packets.py
.venv/bin/python -B output/verification/reduced/entropy.py
.venv/bin/python -B output/verification/reduced/terminal.py --workers 8
.venv/bin/python -B output/verification/reduced/exterior.py --radius-floor 43/100000
~~~

## Additional reconstructions used for the saved report

These commands use a **new** scratch directory and assume the large
local proposal trees listed below. Use a Bash or Zsh session. The
[cold runner documentation](../cold/README.md) describes how to
regenerate missing inputs. The optional archive of Stage 4 proposals
does not include the derived residual, transport and error tables.

~~~sh
set -e
base="$PWD"
py="$base/.venv/bin/python"
run="$base/tmp/reduced-replay-new"
code="$base/plan/centre_cone"
reduced="$base/output/verification/reduced"
"$py" output/verification/cold_replay.py --profile smoke --workers 4 --run-dir "$run"
ref="$run/tree/tmp/track2-cert/RefAplusB.dat"
~~~

All 16 smoke steps passed in the recorded run. Only the first eight
enter the replay join. They check the binary arrays, RT reference,
Hypothesis B, both return enclosures, temporal fit, weak estimate and
characteristic constants. The later legacy smoke checks are useful
regressions. An independent run may stop at `--until s3-characteristic`.

~~~sh
PYTHONUNBUFFERED="" "$py" -B "$code/bondi_dilation_spatial_residual.py" --ref "$ref" \
    --samples 1024 --workers 16 > "$run/spatial-knots.log"
"$py" -B -u "$code/bondi_dilation_high_energy.py" --ref "$ref" \
    --time-cells 2048 --radial-cells 384 > "$run/high.log"
"$py" -B -u "$code/bondi_dilation_joint_source.py" --ref "$ref" \
    --time-cells 2048 --radial-cells 384 --bits 160 --degrees 80 --half-echo \
    --profile "$run/joint.json" > "$run/joint.log"
"$py" -B -u "$code/bondi_dilation_signed_green.py" --ref "$ref" \
    --cache "$run/green" --make-cache --radius 0.9 --interior-weight \
    --arcs 256 --check-center --workers 16 > "$run/inner.log"
~~~

The spatial run uses buffered output to keep worker lines together.
The replay checks the coverage of 5,120 entries, the digests, the
maximum in each degree, and the continuous extension from the strip
bound. The high and joint source transcripts must reproduce the
outward inputs. The complete signed radius-.9 transcript must match
the archived inner calculation. Only its **weighted** row closes.
The unweighted row is an auxiliary comparison. The block digest is
checked independently when recomputing the finite transfer and the
forward packet at weight .715.

The following launch checks write intermediate arrays. Keep those
in a private working directory. The local directories contain several
GB of input. On APFS the copies can also be made with `cp -cR`.

~~~sh
mkdir -p "$run/launch/tmp"
cp -R tmp/stage4-shape tmp/stage4-cubic tmp/stage4-late tmp/stage4-wide-cut \
    "$run/tree/tmp/track2-cert" "$run/launch/tmp/"
(
    cd "$run/launch"
    "$py" -B "$code/bondi_stage4_shape_dual.py" --workers 8 > dual.log
    "$py" -B "$code/bondi_stage4_shape_weight.py" --replay > weight.log
    "$py" -B "$code/bondi_stage4_shape_transport.py" --workers 8 > shape.log
    "$py" -B "$code/bondi_stage4_scaled_cut_transport.py" > scaled.log
    "$py" -B "$code/bondi_stage4_scaled_cut.py" > cut.log
)
"$py" -B "$code/bondi_stage4_clock_transport.py" {0..46} --workers 24 --recheck \
    > "$run/transport.log"
"$py" -B "$reduced/packets.py" --rebuild --workers 10
"$py" -B "$reduced/verify.py" --replay-dir "$run" --rebuild-rt --workers 12 \
    --output "$run/report.json"
~~~

The packet and clock commands use the original local inputs under
`tmp/stage4-clock`, the matching wide-prefix files, and
`tmp/track2-cert/RefAplusB.dat`. The clock comparison recomputes the
prefix and the suffix on all 47 groups. It requires equality with
every saved terminal error array. The compact packet rebuild verifies
the slab hashes and every error array before comparing the exact
radial coefficients. The final runner checks all six launch and
transport transcripts and joins each transport digest to the signed
input used by the adaptive sweep. The signed driver can authenticate
other legacy data, for example a strong matching record before the
dual run. The new slope proof uses the two conditional comparison
columns in the order proved in [entry](entry.md). It does not use an
old matched-eigenvector conclusion as its starting premise.

The report contains log and source digests for comparison. Parallel
worker order can change the spatial transcript hash. The complete
indexed spatial grid and its analytic budgets are checked even then.
Pointing the runner at an existing replay directory checks its products.
It does not itself regenerate the underlying files. All claims remain
subject to the [input boundary](README.md#what-remains-to-establish-independently).

## Independent positive-family residual checks

The large proposed integer polynomials must be present under
`tmp/stage4-shape/lin`, `tmp/stage4-cubic/return`, `tmp/stage4-late`
and `tmp/stage4-clock`. The cap tables also include
`tmp/stage4-wide-cut/res.json`. The [input instructions](../cold/README.md)
describe local reconstruction. No negative branch or terminal fan is
needed by these checks. Set the thread counts before launching the
multi-process computations. The nodal ledger is created exclusively
and should have a new path on each regeneration.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
py="$PWD/.venv/bin/python"
reduced="$PWD/output/verification/reduced"
"$py" -B "$reduced/shape_residual.py" --workers 8 --write
"$py" -B "$reduced/shape_residual_center.py" --workers 8 --guard --write
"$py" -B "$reduced/graph_residual.py" --rebuild --optical --write
"$py" -B "$reduced/ray_residual.py" "$run/nodes.ndjson" --workers 24 --write
"$py" -B "$reduced/signed_transfer.py" --check-cuts --write
"$py" -B "$reduced/verify.py" --workers 12 --replay-dir "$run" --rebuild-rt \
    --residual-ledger "$run/nodes.ndjson" --output "$run/report.json"
~~~

The [shape calculation](shape_residual.md) uses Kronecker substitution
in the time and space variables. The center guard encloses the exact
zero-amplitude trajectory using the two evolved field errors from
the dual comparison. It then reruns both consumers of the enclosed
field arrays. The [graph calculation](graph_residual.md) treats the
last small slab and its physical radius chart. The [late calculation](ray_residual.md)
makes two passes through the positive proposals. In the recorded run
the first pass was launched as `ray_nodes.py` with 26 workers, writing
`tmp/reduced-rays/nodes.ndjson`, followed by `ray_residual.finish` with
24 workers. The single command above runs the same functions in order.
It saves the report only after both passes and the scaled launch pass.
The compact ledger was regenerated by repeating the entire parameter
and jump pass with the same nodal inputs and requiring an exact
match to the first computed ledger hash. To inspect this ledger alone
from the repository root, run

~~~sh
.venv/bin/python -B -c 'import gzip
from output.verification.reduced import ray_residual as r
print(r.inspect_ledger(gzip.decompress(r.BOUNDS.read_bytes()),r.saved_report()))'
~~~

For a partial replay, `shape_residual.py --check` compares the saved
integer bounds to the raw packet and error tables. Using
`ray_residual.py "$run/nodes.ndjson" --reuse --workers 24` repeats all
parameter, seam and launch comparisons conditional on the saved nodal
maxima. It requires an exact ledger hash match to the full run.
The combined runner with `--residual-ledger` joins the independent
records to the signed transport, recomputes the graph series, optical
embedding and both entry cubics, checks the launch changes against
all 25 raw cut files, and recomputes the restart floor on the freshly
generated terminal partition. The numerical implications of a saved
record require its corresponding computation. The combined runner
does not infer them from a hash.
