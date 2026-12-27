# Independent verification of the Stage 4 trapping enclosures

**PASS_GIVEN_SIGNED_RESTART** · 17 December 2026

[Proof addendum](../../output/pdf/stage4_trapping/stage4-trapping.pdf) · [LaTeX](../../paper/stage4_trapping/stage4-trapping.tex) · [Fresh certificate](certificate.json) · [Published-cut comparison](comparison.json)

Both runs reconstruct the interior from the raw terminal polynomial packets. The primary proof does not read any files from the existing trapping calculation. The second run takes the phase domains and stopping times from the published claims. Its worker receives none of the old enclosures. It tests containment only after computing the fresh enclosures.

For the same positive parameter window, the two calculations each give

$$
r_A > 0.004 R_n,\qquad
m_A = r_A/2 > 0.030\,R_0 p^\gamma.
$$

The previous supplement used $0.0034$ and $0.02550$. With the **additional** exterior proof in the [mass supplement](../../paper/stage4_mass/README.md), the improved radius gives $0.030\,p^\gamma<M_f/R_0<527446\,p^\gamma$. Section 9 of the addendum derives the upper bound by rescaling just the late pairing. No exterior mass bound is an input to trapping.

## Results

| Quantity | Independent adaptive run | Prescribed-time run |
| --- | ---: | ---: |
| Closed leaves | 992 | 994 |
| Time steps | 982,602 | 1,572,706 |
| Accepted spacetime boxes including outer endpoints | 4,329,504,330 | 9,664,278,370 |
| Strict lower bound on the smallest slope margin | 1.2876e-10 | 4.1809e-11 |
| Lower bound on area variable S throughout | 0.00213171 | 0.00213039 |
| Upper bound on outgoing J at the outer endpoint | −0.0000180622 | −0.01554490 |
| Lower bound on marginal radius divided by entry radius | 0.00411136 | 0.00404856 |
| Lower bound on marginal mass coefficient | 0.03010450 | 0.03010669 |

The independent run begins with 16 equal intervals in every group. A failed closure or insufficient margin forces subdivision. The program accepts only a complete rational cover. Its own stopping rule requires the upper endpoint of $J$ to fall strictly below $-2^{-16}$. Failed proposals never advance the solution.

The prescribed-time run uses twice the number of time divisions specified by each target, 6,144 radial bins and a separate zero-width endpoint. It reaches the same rational time without an early exit. Every one of the 994 terminal boxes for $(S,J,V,q)$ was contained in the published box. All the recorded density floors, interior lower bounds on $S,\mathcal H$, metric caps and core geometric caps were recovered. The minimum margin for $\mathcal H$ is zero, as allowed for a weak inequality. The new Picard and center inclusions are strictly interior.

These results establish the necessary inequalities by a second calculation. The old solver's internal predictor choices, counts of rejected trials and particular floating-point operations are not certified by this comparison.

## Proof and implementation

| Step | Where to look |
| --- | --- |
| Bind 575 terminal packets to 66 patches and 288 signed bins. Restrict the degree-eight phase polynomials exactly. | [Terminal data](terminal.md), [Python](terminal.py) |
| Bound the change to physical radius, including variations at fixed physical radius, partial cells, label inverses and the log-density error. | [Chart proof](restart.md), [C++](restart.hpp) |
| Enclose the regular center, characteristic feet, full seam trace and corner metric. | [Center proof](center.md), [C++](center.hpp) |
| Check all four Picard inclusions, integrate radial and time faces and verify the strict crossing. | [Annulus](annulus.hpp), [worker](leaf.cpp), Sections 5–7 of the addendum |
| Evaluate binary64 intervals and analytic exponential and logarithm bounds. | [Interval kernel](range.hpp), Section 2 of the addendum |
| Check coverage, clocks, density integrals, strict trapping and paired radius and mass products. | [Primary driver](derive.py), [comparison](check_claims.py) |

The sign $-4\mathcal Z V/S$ in $B_v$ follows from the mixed Einstein equation. The rational oracle evaluates the unsplit expression. A compiled sign mutation changes a controlled value from $-15/2$ to $17/2$ and is detected. Other controls exercise negative scalars, subnormals, partial displacements, missing coverage, zero strict margins, nonpositive densities and phase seams.

## Rebuild

Run from the repository root using Python 3.10 or later with Clang supporting C++20 and strict dynamic rounding. The new computation uses only the standard libraries. No FLINT, Arb, GMP, system transcendental functions or original trapping binaries are required. Tested on little-endian arm64 with Python 3.12.16 and Apple Clang 21.0.0. The runs used 22 and 16 workers. Fewer workers can be used.

The input is the raw positive clock tree from the [review rebuild](../escape-independent/README.md). The default layout is `tmp/stage4-clock`. To check the complete raw and signed stream join, also supply the corresponding fresh `tmp/new-review/stage4` directory. Both paths may be absolute.

```sh
s=review/trapping-independent
clock=tmp/stage4-clock
stage=tmp/new-review/stage4
python3 -B -S "$s/derive.py" --clock "$clock" --stage4 "$stage" --workers 8 --compare "$s"
python3 -B -S "$s/check_claims.py" --clock "$clock" --stage4 "$stage" --workers 8 --compare "$s"
```

Omitting `--stage4` still checks all terminal nodes and the pinned digest of their signed identities. It skips the extra comparison against the fresh node and phase-extension streams. Omitting `--compare` performs a new computation without reference outputs. To save results elsewhere, use `--out tmp/trapping-new`. The worker is always compiled afresh in a temporary directory.

The primary driver needs this directory's seven source files named in the [certificate](certificate.json), the raw clock tree, and these pinned upstream records under `review/`.

- `spectral-independent/certificate.json` and `retention-independent/certificate.json`
- `escape-independent/reset/transfer.json`
- `escape-independent/flow/{paths,launches,receipt}.json`

The second driver additionally uses `escape-independent/trapping/leaves.json` as its challenge set. No scripts in that directory are invoked. I repeated both runs in a minimal directory using separately restored raw proposals and the fresh signed streams. For the primary run the old trapping directory was absent. Both summaries and compressed result streams were byte-identical to the first run.

## Read the records and run the controls

```sh
s=review/trapping-independent
python3 -B -S "$s/review_records.py"
python3 -B -S "$s/test_terminal.py" -v
python3 -B -S "$s/test_restart.py" -v
python3 -B -S "$s/test_range.py" -v
python3 -B -S "$s/test_records.py" -v
python3 -B -S "$s/test_terminal.py" -v --clock tmp/stage4-clock --stage4 tmp/new-review/stage4
```

The first five commands need no raw proposal tree. The four test programs run 22 tests. The final command also checks 264 rational phase evaluations over all 66 patches. These are diagnostic controls. The continuum proof uses the closed interval inclusions and exact polynomial identities.

The [adaptive records](certificate-leaves.jsonl.gz) and [prescribed-cut records](comparison-leaves.jsonl.gz) are gzip-compressed JSON lines, one per leaf. Each report lists the row format, source hashes and SHA-256 of the uncompressed stream. Intervals cross the C++ boundary as exact hexadecimal binary64 values. Each record includes the restricted coefficient hash, mesh, area and flux extrema, all four minimum slope slacks, strict center slack, terminal intervals, counts and exact rational scale bounds. The nominal upper endpoint before the final step does not assert positivity of the true expansion. Its initial value 1 and strict decrease give the unique crossing.

[review_records.py](review_records.py) checks source and stream hashes, coverage and the recorded arithmetic by rational powers. It also checks the optional exterior corollary using the printed bounds of the previous supplement. Reconstructing all interior cells requires the two full runs above.

## Scope and trust

The [signed transfer proof](../../paper/stage4_transfer/README.md) must provide the actual terminal errors on the same proposals. The new worker uses the larger allowances $1/2000$ and $1/2500$ throughout. For the density integral, the driver removes the preliminary tighter multiplier from the exact Bernstein calculation and substitutes the degree-five Taylor lower sum for $\exp(-1/2000)$. The preceding spectral and section estimates, the clock and field identities, smoothness and continuation are mathematical inputs. The full four-stage theorem also needs the exterior argument and identification with the Cauchy development.

The computing assumptions include exact Python integer operations, binary64 with gradual underflow, correct upward rounding of arithmetic operations, strict compiler behavior and correct execution on the host. The proof is computer-assisted and has not been formalized. No published receipt or manuscript is modified by these scripts.
