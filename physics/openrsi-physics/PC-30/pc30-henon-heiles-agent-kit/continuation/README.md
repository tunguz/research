# Continue the 199/200 construction

The bundled search checkpoint contains the matched stable and unstable traces at four phases, their two sets of chord frames and fitted global face directions at **E = 184211/4000000 = 0.04605275**. The next experiment is to measure the actual interval enclosure losses, fit the two saddle passages and run all one-step covering checks. The checkpoint is numerical research data. It has no covering verdict.

## Prepare a clean working directory

Start in the directory containing this README. Keep this shell open for the commands below. Python 3.13, NumPy 2.3.5, SciPy 1.17.1 and mpmath 1.3.0 were used for the included checkpoint. The archives contain Python pickles of NumPy arrays and mpmath numbers. Check the supplied digests before using them.

```sh
GEN=$(pwd -P)
mkdir hh30-search
cd hh30-search
python3.13 -m venv .venv
. .venv/bin/activate
python -m pip install numpy==2.3.5 scipy==1.17.1 mpmath==1.3.0
tar -xzf "$GEN/archive-seeds.tar.gz"
shasum -a 256 -c "$GEN/archive-seeds.sha256"
```

GNU/Linux with GNU C++17 and libquadmath can compile the original numerical map directly.

```sh
python "$GEN/build_search_map.py"
```

On Apple Silicon use the numerical backend tested for the supplied checkpoint. The helper downloads 14.6 MB of pinned headers from conda-forge and expands them under the working directory. An existing Boost include tree also works with `--boost-include`. Both paths use the same archived Taylor integrator and event correction. The portable build uses Boost’s 113-bit `cpp_bin_float_quad` for the search trajectories, so the last digits can differ from GNU binary128. The proof checker uses its own arithmetic. [Boost binary floating-point documentation](https://www.boost.org/doc/libs/1_88_0/libs/multiprecision/doc/html/boost_multiprecision/tut/floats/cpp_bin_float.html)

```sh
python -m pip install zstandard
python "$GEN/fetch_boost_headers.py" vendor/boost
python "$GEN/build_search_map.py" --boost-include vendor/boost/include
```

## Resume at the interval-loss measurement

Use the four numerical checkpoints and a copy of the official checker. Set `CHECKER` to its downloaded absolute path. The helper recognizes the archived checker SHA-256 `b298d6cf4bb78883f90d2257798184f40b63784525f1d75853698fc309eafc16` and the stock Git blob `1a2e8248d06284507a910e99bc51a9e97e778a30`. Build the archive’s C23 fixed-point kernel with Clang. The private checker provides the enclosing Taylor-engine API and the exact geometric predicates. The public archive omits it. [Gated official task files](https://huggingface.co/datasets/OpenPhysics-Bench/openphysics-bench)

```sh
tar -xzf "$GEN/warm-04605275.tar.gz"
shasum -a 256 -c "$GEN/warm-04605275.sha256"
cp "$CHECKER" ./check.py
if ! clang -std=c2x -O3 -fPIC -shared search/fixed96.c -o search/fixed96.so; then
  clang -std=c2x -O3 -fPIC -shared -Xclang -fexperimental-max-bitint-width=256 search/fixed96.c -o search/fixed96.so
fi
python "$GEN/continue_search.py" 0.04605275 budget
python "$GEN/continue_search.py" 0.04605275 candidate
```

Inspect `runs/0.04605275/budget.log` for measured cost against available clearance for each of the four corners. If a cost exceeds capacity, change phases or shapes and run the measurement again in a new output directory. The candidate step differentiates the true multiple-return map, balances corner shifts and fits both saddle passages using the neighboring verified mesh as its subdivision reference. A successful preflight writes `runs/0.04605275/candidate/certificate.json`. The raw geometry can also appear in `candidate-raw/` when a passage or mesh test fails. Read the last lines of the log and the helper's exit status. For a completed preflight, run the independent full checker as documented in the kit, retaining its exact output and certificate digest. The direct stock command from this directory is

```sh
RSI_CHECK_WORKERS=8 python check.py runs/0.04605275/candidate
```

## Regenerate at another energy

To repeat the numerical stages from scratch, use a different run directory at the same energy, or a nearby decimal. Small steps around the anchor energies are appropriate for this particular predictor. These first three stages run without the private checker.

```sh
E=0.04605275
OUT=runs/rebuild-04605275
python "$GEN/continue_search.py" "$E" geometry --run "$OUT"
python "$GEN/continue_search.py" "$E" transfer --run "$OUT"
python "$GEN/continue_search.py" "$E" smooth --run "$OUT"
```

To use the regenerated shapes, follow with `budget --run "$OUT"` and `candidate --run "$OUT"` using the same energy and the compiled kernel. Each stage leaves its log and binary outputs. A new output directory keeps changed fits separate and prevents stale interval-loss caches. To explore phase weights, the smoothing radius or cut indices, copy the original command from the Python helper and give its outputs a fresh stem.

## What has been run at the lower energy

The predictor interpolated four archived geometries at 0.0460527, 0.0460528, 0.0460529 and 0.046053. It then corrected the two saddle fixed points, matched the stable and unstable manifold traces at each of four phases, and transported the trajectories to obtain new chord frames. It used the parent run's four shooting weights `[.003213,.002779,.007321,.014560]` and exponent 2.45. The fit transferred the successful 0.04605276 face directions, then smoothed them at the new energy in rounds of three and four. The following numbers are search-model estimates read from the supplied logs.

| Arc and corner | Modeled cost after smoothing | Estimated capacity |
|---|---:|---:|
| Arc 0, first | 0.00321285 | 0.00322094 |
| Arc 0, second | 0.00277888 | 0.00278587 |
| Arc 1, first | 0.00731666 | 0.00732975 |
| Arc 1, second | 0.01455130 | 0.01457741 |

Restored secant constraints stayed positive. The absolute manifold gap components were of order 10⁻¹⁴. Tangential matching residuals were below 2 × 10⁻³¹. The one-core Mac timings were 44.22 seconds for geometry, 2.24 for shape transfer, 5.31 for the first smoothing and 2.83 for the second. The smaller positive relative cost slack is about 0.18%, so interval-width loss or a single bent exit face can still exhaust it. The public 0.04605276 run used 200 boxes and cannot absorb extra boxes without compensating elsewhere.

The three unvalidated archived files at exactly 0.046052, `trials/adj052/certificate.json`, `trials/filter052/certificate.json` and `trials/sadd052/certificate.json`, each contain 200 boxes and 201 edges. Their search logs finish with negative sampled weighted margins. At 0.0460527 the earlier `ready0527.log` ends with a failed sampled junction. Use them to diagnose geometric loss if the closer continuation stalls. They can be retrieved from the full public workspace. [Original research workspace](https://huggingface.co/datasets/OpenPhysics-Bench/openphysics-trajectories-main/resolve/785c860695263a144e9456e248a73a1d5ea43250/runs/as1-hh-astra-1/workspace.tar.gz)

## Source and provenance

`archive-seeds.tar.gz` contains the archived programs and their imported modules, the four geometric anchors, the neighboring successful shape, and the older saddle template and reference mesh needed by the final fit. All original member bytes were checked against the public run manifest. The warm-start archive was produced locally. A separate clean-directory control rebuilt the 0.04605276 geometry in 41.78 seconds and recovered all four published capacities at the displayed precision. Verify individual files with the adjacent lists of SHA-256 digests. OpenPhysics Bench's research-use and attribution terms and canary are reproduced in `UPSTREAM-TERMS.md`. [Archived run directory](https://huggingface.co/datasets/OpenPhysics-Bench/openphysics-trajectories-main/tree/785c860695263a144e9456e248a73a1d5ea43250/runs/as1-hh-astra-1) · [Timed transcript](https://huggingface.co/datasets/OpenPhysics-Bench/openphysics-trajectories-main/blob/785c860695263a144e9456e248a73a1d5ea43250/steps/as1-hh-astra-1.jsonl)
