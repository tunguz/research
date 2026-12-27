# A spherical threshold for scalar collapse and the final Bondi mass

**Illustrated review edition of 17 December 2026** • Conditional computer-assisted proof • Unrefereed

Start with `choptuik-review.pdf`. Section 1 states the hypotheses separately from the conclusions. Sections 2–4 address the analytic background, spectrum and graph. Sections 5–6 take one specified family to its spacetime outcomes. Section 7 explains how much the mass estimate says about the critical exponent. Appendix A describes the numerical evidence and remaining trust assumptions.

The source of this edition is `paper/four_stage_review/paper.tex`. The earlier `paper/four_stage_audit/` sources and older mathematical notes are retained for comparison and to preserve existing hashes. Some of those documents describe superseded bounds. Use this edition and `review/chain-audit/` for the revised inequalities. Old links to the entire development checkout or to optional provenance archives may point outside this packet.

## Unpack and verify

Download the compact review packet `choptuik-review.zip`. For a new numerical build also obtain the separate ZIP64 file `choptuik-proposals.zip`. Keep both archives outside the empty directory where you unpack them. Compare the outer files against the accompanying SHA256SUMS using `shasum -a 256` or `sha256sum`. These are integrity checks. The packet has no cryptographic signature.

Use the following from an empty directory, with the two archives in its parent. All further commands use this unpacked directory as the working directory.

~~~sh
python3 -m zipfile -e ../choptuik-review.zip .
shasum -a 256 -c REFEREE.sha256
mkdir build
tectonic -o build paper/four_stage_review/paper.tex
~~~

For typesetting alone, the optional smaller archive `choptuik-latex.zip` contains the manuscript, figure backgrounds, TeX labels and illustration scripts. Compile `paper.tex` from its extracted directory, keeping the `figures/` subdirectory in place. It requires no numerical inputs.

The PDF bookmarks include all twelve figures. For a quick visual introduction, start with the echo and the three outcomes in Figures 1 and 2, then follow the growth rate, tuning and mass law in Figures 5–7 and 11. The illustrations add no proof hypotheses. The compact packet supplies the data needed to redraw them as described in `paper/four_stage_review/figures/README.md`.

The compact packet includes the PDF, sources, audit, component proofs, programs, numerical reports, two RT tables, manifests and 695 raw inputs for the shorter checks. The supplement contains 95,003 other raw inputs. The two inventories are disjoint. Unpack them into the same directory, preserving all names under `tmp/`. Leave the extracted inputs in place when choosing a separate scratch directory.

## Reproduction levels

The comparison machine used arm64 macOS, Apple clang 21, CPython 3.12.16, NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0, python-flint 0.9.0 with FLINT 3.6.0, pytest and GMP including C++ bindings. Use a 64-bit little-endian platform with 64-bit long, C++20, signed and unsigned 128-bit integers, IEEE binary64 with gradual underflow, and a compiler honoring dynamic rounding and disabled floating-point contraction. Set GMP_PREFIX if the headers and libraries need a nonstandard prefix. Activate an environment containing the listed dependencies and use its Python executable throughout. The driver uses isolated standard-library checks and starts separate interpreters for packages that need dependencies. Keep Python assertions enabled.

**Short review.** Run the following with the compact packet alone. The first command checks the inventory, rational and symbolic interfaces, saved results, targeted negative controls and native arithmetic probe. It requires SymPy and clang++. The second checks selected bounds as printed in this edition. Neither regenerates the large interval enclosures.

~~~sh
python -B -S review/chain-audit/replay.py
python -B -S paper/four_stage_review/check_claims.py
~~~

**Fresh numerical proof.** Extract the supplement once, then run the driver with an unused destination. The RT calculation alone needs roughly 35 GiB of free temporary space in addition to the unpacked inputs, substantial memory for the dense matrix and LAPACK workspace, and a suitable TMPDIR. The launch below uses 16 workers. The driver stages the independent implementations sequentially and checks the rebuilt reports and streams. It will also run the component tests. See each package README for individual runs.

~~~sh
python -m zipfile -e ../choptuik-proposals.zip .
python -B -S paper/four_stage_review/bundle.py --verify-inputs
python -B -S review/chain-audit/replay.py --new tmp/new-review --workers 16
python -B -S review/chain-audit/replay.py --collect tmp/new-review
~~~

The input check verifies the decompressed payload hashes of all 95,698 proposals against the ordered inventory. Run the test suites in the groups used by the driver. Two separate packages have a test module named `test_exterior.py`, so collecting every directory in one pytest process can cause a module name collision.

The second invocation of the driver rechecks an existing local run. Its value depends on trust in those files. Some intermediate floating proposals may differ across BLAS implementations. A mismatch requires examination of the regenerated enclosures and inputs. Do not silently replace the comparison targets. The separate optional `witnesses.py` comparison needs the original source and release archives, which are outside this packet. It is unnecessary for the proof from the included inputs. The archived 207-step procedure has a known failure and is excluded.

## Referee checklist

1. Compare the joint norm, inverse coverage and tails, then the exact RT reference, half-period and phase passed to Stage 2. See `review/chain-audit/stage1.md` and `review/rt-independent/`.
2. Audit the trial residual, the full continuum count and the line normalization separately. Follow `stage2.md` in the audit directory, `review/trial-independent/` and `review/spectral-independent/`. Check the independent root count in `contour.py`.
3. Check the loss of a derivative, the two coordinate directions, compatibility of the graphs, and the converse for retained orbits. Compare `stage3.md` with `review/retention-independent/graph.md`. The numerical one-turn estimate does not give a radius for the graph.
4. Check the same signed parameter at every reset, closed phase covers, trapping, escape, the complete negative cut and the equality of limiting masses. Compare `stage4.md`, `arithmetic.md`, `cylinder.py` and `review/escape-independent/`. Review the rounding modes and primitive operations separately from the comparison proof.
5. Check vertex regularity, characteristic uniqueness, the time average, completeness, the spacelike end and both Cauchy inclusions against `review/chain-audit/global.md` and the cited Cauchy theorem. These deductions require mathematical review even when every program passes.

The stored `review/chain-audit/receipt.json` records PASS_CONDITIONAL for the numerical chain and the associated hand arguments, including the supplements. It predates the revised manuscript. Its evidence manifest pins the older sources. The packet's REFEREE.sha256 separately binds the new text, PDF and compact files. This distinction keeps the earlier receipt verifiable without treating it as a referee's endorsement of the revision.
