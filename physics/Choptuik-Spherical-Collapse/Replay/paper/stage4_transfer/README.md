# Stage 4 proof supplement

[Read the supplement](../../output/pdf/stage4_transfer/stage4-transfer.pdf) · [LaTeX source](stage4-transfer.tex) · [Strict guard trace](strict-guards.csv.gz)

This is a companion to the [illustrated review paper](../../paper/four_stage_review/paper.tex) at commit `4018f4be1425d0a515e81c9872af8cadaa803331`. It leaves the released manuscript and receipts intact. The new result is conditional on the analytic and numerical inputs stated in Sections 1 and 8.

## Reading guide

| Question | Argument |
| --- | --- |
| Why does a successful comparison continue the actual solution? | [Section 2](regularity.tex) proves local existence, continuation in each finite norm, Bondi reconstruction, axis regularity and compatibility of successive cuts. |
| Why do finitely many polynomial tests cover all phases? | [Section 3](interpolation.tex) bounds the interpolation defect of every nonlinear row, time-face restriction, divided first jumps and both uses of the five-node stencil. |
| Why does the finite strip calculation dominate the continuum? | [Section 4](comparison.tex) derives the signed variation kernels and uses a positive-excess Grönwall proof for the simultaneous strip test. |
| Which radius and clock are compared? | [Section 5](terminal.tex) derives the physical response and the quadratic remainder with the time displacement kept unknown. |
| Why can the number of returns diverge? | [Section 6](induction.tex) proves growing-vector regularity before absorbing its derivative, separates the two gauge directions, sums the transient, and checks a geometric envelope for the final sixteen small returns. |
| How do the closed groups connect? | [Section 7](handoff.tex) follows the true amplitude through four polynomial resets, the signed cut, refits and every launch tolerance. |
| What still depends on the implementation? | [Section 8](evidence.tex) separates the exact checks from the interval enclosures and the instrumented replay. |

The strengthened uniform estimates are `E_(n-21) < 4.83e10` and `E_(n-5) < .00730`. The earlier proof used `5e10` and `.00734`. The reset proof needs only `.015`. The argument does not require a nonlinear Stage 3 graph bound. It still uses the identification of the linearized physical return, the spectral projections including their power bounds at zero, the trial estimates and the section coefficients. The later trapped-sphere, mass, dispersion and Cauchy arguments have their own obligations.

## Checks from a checkout

Run from the repository root. These four commands use only the Python standard library and the data in the checkout. The programs verify selected input hashes against the [evidence manifest](../../review/chain-audit/evidence.sha256). The guard reader accepts any candidate trace to support independent replay and mutation testing.

```sh
s=paper/stage4_transfer
python3 -B -S "$s/check_bounds.py"
python3 -B -S "$s/check_handoff.py"
python3 -B -S "$s/check_guards.py" "$s/strict-guards.csv.gz"
python3 -B -S "$s/test_controls.py" -v
```

The first program checks the Bernstein bounds directly on the final grids, the scalar bounds on the variations, and both signs of the geometric induction including the edge history. The second computes the reset recurrence from its input columns and nominal prices, checks every launch and verifies the 400 path summaries. The largest launch fractions rounded up were 0.727066901988 and 0.733102005960. The controls reject equality at the guard, a failed trial relabelled successful, a missing chart and an excessive predecessor gain.

## Checks from a fresh build

Use the [review rebuild instructions](../../review/escape-independent/README.md) and the release inputs. The example assumes the standard layout `tmp/new-review/stage4` with raw proposal trees under `tmp/stage4-{shape,clock,late,negative}`. If the build is in a separate tree, give its absolute path as `stage`. The grandparent of that directory must contain the four raw trees.

```sh
s=paper/stage4_transfer
stage=tmp/new-review/stage4
python3 -B -S "$s/check_charts.py" "$stage"
python3 -B -S "$s/check_shape.py" "$stage"
```

- The ordinary check starts from the pinned `build1/nodes.ndjson`, phase masses and face data in `extend/`. It reproduces 117,535 scalar charges in `cost.json` by integer polynomial multiplication and rational bounds. It binds the first faces to the signed launch data. The separate radial launch estimates remain inputs.
- The shape check reads 645 raw polynomial files and the 4,515 nodal charges in `stencil.ndjson`. It regenerates the entire `coeff.json` byte for byte, including the 5,160 field masses and 3,483 residual and jump entries.
- Neither program proves the supplied nodal charges themselves. The ordinary phase masses, field ranges and the interval sweeps require separate verification.

## Reproducing the guard trace

The optional replay requires Python 3.10 or later, a C++20 compiler and POSIX fork. It compiles the **reviewed** range and sweep kernels in a temporary directory and records their calls. It reads proposals and derived data from the specified fresh build. Use a new filename for the output. Diagnostic messages about failed tube iterations may appear during retries.

```sh
s=paper/stage4_transfer
stage=tmp/new-review/stage4
mkdir -p tmp/stage4_transfer
out=tmp/stage4_transfer/replayed-guards.csv.gz
python3 -B -S "$s/record_guards.py" "$stage" "$out" --workers 8
python3 -B -S "$s/check_guards.py" "$out"
gzip -dc "$out" | shasum -a 256
gzip -dc "$s/strict-guards.csv.gz" | shasum -a 256
```

The reader reconstructs the required phase restrictions and checks the exact binary64 inequality for every accepted chart, independently of the solver. The supplied trace covers 146,492 accepted calls on 400 paths, plus 128 code-1 rejections and 300 guard rejections. The maximum accepted error divided by the guard was at most 0.999803168973. The reader also checks that reported path peaks and retry counts agree. Only the replay observes whether a failed call leaves its input buffer unchanged.

The trace records maximum errors and guards at the kernel boundary. It does not contain the trial vectors, the derivative matrices, or a proof of the outward rounding of the underlying arithmetic. A new implementation of those operations would go beyond these checks.

## Building the supplement

```sh
mkdir -p output/pdf/stage4_transfer
tectonic -X compile -o output/pdf/stage4_transfer paper/stage4_transfer/stage4-transfer.tex
```

The source has no dependency on the untracked referee directories. Only the two fresh-build checks and the optional replay need the intermediate files from a full rebuild.
