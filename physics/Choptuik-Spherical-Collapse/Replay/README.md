# Reproducing the spherical-collapse calculations

Bojan Tunguz, TabulAI · Version 1.0.0 · 26 December 2026

[Paper on alphaXiv](https://www.alphaxiv.org/abs/2612.scalar-collapse-bondi-mass-threshold) · [Paper DOI](https://doi.org/10.83249/cmmy-xs58) · [Source and figures](https://github.com/tunguz/research/tree/main/physics/Choptuik-Spherical-Collapse) · [Rights and attribution](NOTICE.md)

The paper gives two-sided bounds on the final Bondi mass for the specified family of spherical Cauchy data. The local results use H1–H2 and the global conclusions use H1–H4. This package lets readers check saved evidence, reconstruct the six supplements and run the numerical programs. The mathematical arguments and assumptions are given in the [current article](paper/four_stage_external/paper.tex).

## Choose a check

Run these commands from the directory containing this README. Python 3.11 or later with the standard library suffices for all three preparation modes. Each creates a **new** work directory outside this tree. Keep the data ZIPs compressed in the directory specified by `--inputs`.

| Mode | Required inputs in addition to this source tree | What the command checks |
|---|---|---|
| `article` | Reiterer–Trubowitz tables | Reassembles S1–S6, compares the printed endpoints, checks margin classifications and tests the interfaces between proof stages. |
| `quick` | Tables and `choptuik-compact-inputs.zip` (217 MB) | Adds the saved chain of numerical interfaces using 695 inputs. |
| `prepare` | Tables and both input ZIPs, including `choptuik-proposals.zip` (6.59 GB) | Checks all 95,698 decompressed payloads against the logical inventory and prepares a full working copy. |

The tables are supplied directly by [Reiterer and Trubowitz, arXiv:1203.3766v1](https://arxiv.org/abs/1203.3766v1). Only two named files are read from their source archive. The loader verifies the original bytes and reproduces the archived XZ representation of the refined table with preset 3. See the [file names and hashes](output/verification/inputs/rt/README.md). A directory containing both verified tables in the archived representation also works with `--rt`.

~~~sh
shasum -a 256 -c FILES.sha256
curl -fL https://arxiv.org/src/1203.3766v1 -o ../rt-v1.tar.gz
python3 -B prepare.py article ../article-check --rt ../rt-v1.tar.gz
~~~

For the numerical inputs, set `data` to the directory holding the downloaded ZIPs. If you extracted `choptuik-replay.zip` beside them, the default below is correct.

~~~sh
data="$PWD/.."
python3 -B prepare.py quick ../quick-check --rt ../rt-v1.tar.gz --inputs "$data"
work="$PWD/../numerical-check"
python3 -B prepare.py prepare "$work" --rt ../rt-v1.tar.gz --inputs "$data"
~~~

The input inventory has SHA-256 `71621ad5f61ddcf171daa90db809ff39c53d819001615c4bd0d25a7bea048960`. Archive hashes are also pinned in [prepare.py](prepare.py). Allow about 10 GB of working space for preparation in addition to downloads.

## Run the numerical checks

Use an unoptimized 64-bit Python interpreter. The tested package versions are in [requirements.txt](requirements.txt). The package checks used Python 3.14.2 on Apple silicon. A different Python version may require different wheels.

~~~sh
python3 -m venv ../numerical-env
export PYTHON="$PWD/../numerical-env/bin/python"
"$PYTHON" -m pip install -r requirements.txt
"$PYTHON" -E -B -S check-components.py "$work" --jobs 4
~~~

The 45 commands write individual logs and `checks.json` under `$work/components`. Use a new `--output` directory to repeat them. For the C++ programs install Clang with C++20, signed 128-bit integers, UBSan, GMP with GMPXX, and zlib on a little-endian LP64 host. Set `GMP_PREFIX` to the installation prefix if Homebrew cannot find it. Set `ZIG` to a Zig 0.14.1 executable to include the additional compiler used in the historical run. The preflight compiles a small test program.

~~~sh
export JOBS=4
bash full-replay.sh check "$work"
~~~

For just the interval tests, run `bash full-replay.sh interval "$work"`. For the entire reconstruction, use the command below. Each option needs its own freshly prepared copy. Allow at least 65 GiB of additional scratch space. The [reference calculation](review/rt-reconstruction/README.md#reproduction) recommends at least 64 GiB of memory. Review the [historical command sequence](review/whole-reconstruction-audit/COMMANDS.md) for the stages and resource requirements.

~~~sh
bash full-replay.sh recompute "$work"
~~~

The full driver rebuilds the numerical witnesses, requests all 56 checks and runs the margin and P15 comparisons. Inspect `$work/rebuild/tmp/whole-audit-repeat/final/checks.json` and the new interval receipt. The [historical whole-proof certificate](review/whole-reconstruction-audit/certificate.json) includes machine-specific evidence and source hashes. The public driver does not issue that certificate. For figure regeneration, follow the [figure instructions](paper/four_stage_external/figures/README.md) in a disposable `rebuild` copy with a separate [drawing environment](requirements-figures.txt).

## What was checked for this release

- All 24 source inventories and six groups of saved endpoint comparisons matched the [18 December reconstruction](review/whole-reconstruction-audit/README.md). All six supplements regenerated byte for byte. Five tests of the joins passed. The margin ledger contains 50 passes and seven expected failed comparisons. The self-test rejected all six injected changes.
- Both input archives were verified, including each decompressed payload. All [45 component commands](validation/components.json) returned zero. Their log hashes identify one run and can vary with timings.
- The [nine interval tests](validation/interval/receipt.json) passed with Clang and UBSan. Eight of ten report hashes, including the separate diagnostics, matched the [archived receipt](review/interval-independent/receipt.json). The [binary report](validation/interval/binary.json) and [call tests](validation/interval/calls/receipt.json) differ in recorded compiler, environment, compiler coverage or loader identity. The release check used no second compiler.
- The release checks did not rerun the full solver sequence or the 11 additional jobs in the 56-command run. Receipt and file comparisons alone cannot verify the analytical arguments, the enclosure implementations or the machine arithmetic.

## Provenance

The current publication source is in `paper/four_stage_external`. Earlier sources under `paper` and `review` retain the names, historical commands and cross-references used by the certificates. Some refer to development files outside this distribution. Use the commands above for this package. The [source check](check-archive.py) compares the original scoped files with the saved receipt before running the component tests.

The interval suite uses the historical and corrected C++ implementations as controls. [control-sources.py](control-sources.py) changes one file lookup in a separate `interval-source` copy. It reads two hash-checked source files from `controls` in place of a private Git history lookup. The original verifier and the mathematical tests in `rebuild` remain unchanged. This accounts for a source hash difference even on otherwise identical hardware.

Only the numerical dependencies and public reproducibility materials are distributed here. The two external tables, private repository history and internal correspondence are excluded. See [NOTICE.md](NOTICE.md) for license terms.
