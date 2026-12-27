# Stage 4 negative sweeps and joint edge enclosures

**PASS_CONDITIONAL_NEGATIVE_SWEEPS** · 17 December 2026

[Certificate](certificate.json) · [Physical join and face proof](join.md) · [Moving-section data](moving.json) · [Early optical data](early.json) · [Rebuild](rebuild.py)

For the negative branch of the [review paper](../../paper/four_stage_review/global.tex), the calculation verifies all five simultaneous edge inequalities and the weak-core estimates used by the [dispersion supplement](../../paper/stage4_dispersion/weak.tex). It covers the whole parameter interval of the negative window under the hypotheses in [the join proof, §1](join.md). The comparison is uniform within each closed phase tile. In particular the joint table is a statement about every time on the ray.

## Main results

Globally $0\le k_b\le .518262422546$ and $|q_b|\le .339004440410$. Write $W=Q_b=r h_r$ at the boundary. For every row containing $k_b$, the two bounds in bold hold together.

| Closed interval for $k_b$ | Boxes meeting row | Required minimum $\lvert q_b\rvert$ | Verified minimum bound | Required maximum $\lvert W\rvert$ | Verified maximum bound |
|---|---:|---:|---:|---:|---:|
| [0, .470] | 119,153 | 0 | **0** | .202 | **.199136114940** |
| [.470, .490] | 10,536 | .124 | **.135058442945** | .178 | **.174089448104** |
| [.490, .500] | 7,050 | .150 | **.166120382634** | .169 | **.161353281402** |
| [.500, .510] | 5,148 | .165 | **.184024227370** | .162 | **.152076405278** |
| [.510, .520] | 2,332 | .180 | **.206240510249** | .155 | **.138413686567** |

The count uses the 4096 optical cells and the predecessor, signed cut, prefix and suffix comparisons. It counts a reused cover once and a box intersecting multiple rows in each. Auxiliary comparisons are checked independently. The extrema are bounds on enclosures, with no assertion that a solution attains them.

| Last physical cone | Verified inequality | Limiting group and bin, zero based |
|---|---:|---:|
| Radius ratio, lower | $R_w/R_c\ge.010593538386$ | 0, 0 |
| Radius ratio, upper | $R_w/R_c\le.048634126781$ | 13, 7 |
| Entire core | $\sup \lvert Q\rvert\le.108687509388$ | 5, 0 |
| Scaled radial derivative | $R_w\sup \lvert h_r\rvert\le.793060992868$ | 3, 0 |

The first whole-strip estimate allowed $R_w/R_c$ down to about .010557584. That was insufficient for the printed .01055762. The [separate endpoint integral](face.py) uses the last density face and the accepted log error to resolve it. The other bounds also clear the printed thresholds. The worst launch uses at most .508866449193 of the new budget $6\cdot10^{-12}(1+x+x^2)$ for group upper endpoint $x$. The largest used fraction of a transport guard is at most .573832985025.

## Independence and proof structure

The calculation starts with [pinned data](inputs.json). It uses 35,106 raw polynomial files, nine negative cut templates, the dyadic background wave, refined direction and quadratic mode, the 129-vertex weight and the RT reference table. The weight is a chosen test function whose required properties are checked directly. The raw proposals define trial polynomials. Regenerating the search for good trial polynomials is unnecessary for proving their residual bounds.

The reconstruction imports no code from the published implementation. It reads no archived nodal ledger, launch allowances, fitted periodic trace, clock witness, response arrays or previous sweep reports. It uses the mathematical equations and definitions of the project. The following steps give a dependency order for reviewing the new work.

1. [Products, defects, jumps and launch](defects.md) reconstruct 245,742 nodal prices using GMP, then exact rational interpolation and phase remainder bounds.
2. [Field ranges](ranges.md) enclose all seven polynomial fields on 68,829,184 space-time cells. Signed Bernstein restrictions precede the curvature and machine error charges.
3. [Transport comparison](sweep.md) recovers the constrained sources, accounts for the signed nonlocal Jacobian and checks a simultaneous supersolution on each strip. Six initial comparisons, fourteen prefixes and 112 suffixes use 130,304 strips. The late part uses 117,920 distinct strips, or 141,440 when each prefix is counted for each path.
4. [Section response and clocks](section.md) reconstruct both crossings, including a new degree-nine time witness. [Nominal wave verification](nominal.md) uses a two-variable Fourier interpolation with explicit complex tails at the same proposed times.
5. [Early RT trace](early.md) reconstructs the joint trace and its padding from the original optical series. [Physical join](join.md) verifies the matched error prices, all 56 predecessor applications, fourteen launch prices, the closed joint rows and 112 final cuts. Computing the suffixes with provisional budgets is logically valid because the subsequent launch proof uses only the earlier comparisons.

The remaining mathematical assumptions are the selected RT solution and its weighted correction, the section and multiplier identifications, the profile approximations and RT derivative caps, the early nonlinear induction and the continuous geometric interpretation specified in [the join proof](join.md). Correct integer, compiler, rounding and ball arithmetic are also assumed. The main interval sweeps use directed binary64 arithmetic. Only the moving-section branch uses python-flint with Arb and Acb. This result does not certify the entire four-stage theorem, the subsequent exterior barrier, global continuation or Cauchy identification. The physical edge enclosures were the inputs left open by the separate [contact check](../../paper/stage4_dispersion/check_strips.py).

## Reproduce in a clean directory

Use the repository root and the raw archive described in the [release verification prompt](../../FOUR_STAGE_INDEPENDENT_VERIFICATION_PROMPT.md). Extract the verified concatenated proposal archive so that the raw root contains the directories named in [inputs.py](inputs.py). The default root is `tmp/`. The negative subset was checked against the complete 95,698-payload decompressed release root. To repeat the full check, pass `--release` with a pristine proposal tree. The ordinary command checks all inputs it uses. No download is performed.

The reference platform uses little-endian arm64, Apple Clang 21, C++20, GMP with gmpxx, zlib, Python 3.12 and python-flint 0.9.0 with FLINT 3.6.0. Allow about 8 GiB of scratch beyond the inputs. The driver rejects an existing work directory. Add `--gmp /path/to/prefix` when headers and libraries are outside the system paths.

~~~sh
set -eu
s=review/negative-independent
b=tmp/negative-review-clean
py=.venv/bin/python
"$py" -B -S "$s/rebuild.py" "$b" --jobs 16 --raw tmp
cmp "$b/certificate.json" "$s/certificate.json"
cmp "$b/early.json" "$s/early.json"
cmp "$b/moving.json" "$s/moving.json"
~~~

The clean 28-worker run and the separately assembled run produced byte-identical certificates, moving-section data and optical covers. This includes matching digests for the two streams of nodal and phase data and all range and sweep files. The clean run's certificate SHA-256 was `ecb967952be1c278cb929d9a920db540511df285555d5623ad697b3ff508ff4f`.

The rebuild must exit successfully. The three byte comparisons additionally check reproducibility on the reference configuration. Different valid directed enclosures or Newton proposals may change hashes on a different toolchain. Any difference needs investigation. The certificate alone is a compact summary. Its hashes bind fresh outputs and cannot establish a numerical inequality without the calculations. For the grouped digests [collect.py](collect.py) hashes sorted lines of file SHA-256, two spaces, basename and newline. These cover the 130 range files and 410 sweep files. The sweep group includes all plans, traces, terminal arrays and fourteen binary restart states. The output directory retains these for inspection. The per-path order and scales are in the certificate.

For additional controls run the following in the same shell. The tests use the default raw tree for the direct time witness check.

~~~sh
"$py" -B -S "$s/test_defects.py" "$b/node_costs"
"$py" -B -S "$s/test_ranges.py" tmp "$b/ranges"
"$py" -B -S "$s/test_kernel.py" -v
"$py" -B -S "$s/early_tests.py" -v
"$py" -B -S "$s/early.py" --double
"$py" -B "$s/section_tests.py" -v
"$py" -B "$s/test_join.py" -v
~~~

The controls passed on 28 exact test polynomials, 252 exact range boxes and 44 unit tests across four suites. The doubled optical cover also passed. See [the arithmetic controls](tests.md) for their scope.

**Optional comparisons after rebuilding.** An exploratory run used Fable's independently computed nodal products. The final build starts again from raw inputs. [The post-run nodal comparison](defects.md) found no undercharge against Fable's exact results. Separately, [compare.py](compare.py) reads the published arrays and checks the ten corresponding terminal columns, including normalization of the forced columns. All 20,480 entries were strictly smaller in the new enclosures. The largest ratio was at most .979968171657. This comparison is solely a diagnostic. The proof uses the new bounds directly.

~~~sh
"$py" -B -S "$s/compare.py" "$b" > "$b/comparison.json"
cmp "$b/comparison.json" "$s/comparison.json"
~~~
