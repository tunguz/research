# Stage 2B revisited from the RT table

**17 December 2026 · PASS_CONDITIONAL**

[Summary certificate](certificate.json) · [Cold rebuild receipt](receipt.json) ·
[Exact checks](verify.py) · [Rebuild](rebuild.py) · [Transfer to the earlier comparison](transfer.md)

The [referee report](../four-stage-independent-2026-12-17/REPORT.md)
left the all-phase high source, the spatial columns and the complex
strip bounds dependent on the supplied Stage 2B calculation. It also
identified the rigorous Gram enclosures as an outstanding check.
This supplement supplies new calculations for these estimates and
for their interfaces with the finite comparison. All indices start
at zero. Let \(P\) denote the orthogonal projection onto the
81-dimensional space of anchored polynomials of degree at most 80.
Write \(Q=I-P\).

## What was verified

| Quantity | New upper bound | Earlier ceiling |
|---|---:|---:|
| \(\|NQ\|_{H\to H}\) | 0.077621351149141 | 0.085351774 |
| \(\|N\|_{L^2(dx)\to H}\) | 125.364145667903645 | 140.849448102 |
| \(\|N\|_{H\to H}\) | 153.539094463153085 | 172.504639202 |
| Signed form on unit high inputs | 0.010267161194276 | 0.011927694 |
| Hilbert–Schmidt error at knots, all output modes | 3.038151e-15 | 3.039e-15 |
| Uniform low output error \(\|PNP-B_f P\|\) | 1.979175e-10 | 4.266e-10 |
| Full output error, degrees 0–48 | 3.949946e-7 | 3.950e-7 |
| Full output error, degrees 49–64 | 1.316818e-4 | 1.317e-4 |
| Full output error, degrees 65–80 | 0.01371533 | 0.013718 |

The clock satisfies \(c\ge0.247098189617238\) and the radial Jacobian
\(J\ge0.353818101767945\). At damping 0.045 the high-mode energy
reserve \(0.045+\nu/2-\|NQ\|\) is at least 0.051532188332583.
The three band bounds include the infinite radial output, both
polynomial choices at panel seams and the closing interval of the
period. The check also compares against the unrounded band ceilings
used in the published gain calculation.

### Proof path

1. [High input and whole operator](high/README.md). Enclose the true
   coefficients on 8,388,608 phase and radius rectangles. Project the
   high Hardy kernel analytically, form the squared residual in exact
   integers, then bound it on each cell by Bernstein coefficients.
   Integrate bounds on the linearized constraints, including the axis
   and both directions of the centered lapse. A second mesh with
   3,072 by 1,344 cells passes separately.
2. [True phase and rays](rays/README.md). Use every reference mode,
   dense real Fourier synthesis and a 769-point cosine projection.
   Enclose the unknown corrections through three radial derivatives.
   A second parser and direct Taylor calculation check 24,576 point
   derivatives and 2,048 scalars.
3. [Low inputs](space/README.md). Evaluate all 82,944 columns in a
   factored radial variation. Use residuals for the elementary
   operations, a direct binomial Legendre transform and an exact
   32nd-power singular-value bound. The largest error at the worst
   knot is attributable to storage.
4. [Continuum transfer](time/README.md). Integer and rational arithmetic
   enclose the complex families. A trigonometric approximation and
   cyclic differences bound time derivatives without evaluating them
   on a time mesh. Check all 80,621,568 coefficients by a second
   interpolation formula. The resulting time polynomial is byte-identical
   to the one used in the finite spectral comparison.
5. [Evolution and Grams](gram/README.md). Solve separately from the
   left and right endpoints on all 2,048 panels, charge the actual
   polynomial ODE defects, and integrate every monomial pair. This
   encloses 1,679,616 transition entries and 8,398,080 Gram entries,
   and bounds 1,536 causal costs, over 256 blocks.
6. [Interface proof](transfer.md). Price the changed spatial samples
   exactly. The earlier trace-control boxes are boxes for **upper**
   Grams. A direct test for containment of the true enclosures fails
   on 6,941 entries. An explicit symmetric correction satisfies the
   necessary matrix inequality in every block. The other 1,024 Grams
   fit without a correction. This verifies precisely the input needed
   for the downstream mixed signed terms.

The [two additional checks](printed.md) cover the manuscript's
larger analytic correction disk and the original midpoint Taylor
inequality. The main proof uses its own choices of auxiliary families
and integration coordinates.

The cold run with 28 workers and both optional comparisons regenerated
all 14 records byte for byte in 7 minutes 16 seconds on this machine.
The 60 tests passed, including fault controls for signed arithmetic,
interpolation, undersized error budgets, causal costs and matrix order.

## Reproduction

Use Python 3.12 with python-flint 0.9.0, FLINT 3.6.0, NumPy 2.5.5
and pytest. The recorded runs used macOS arm64. The parallel high
calculation needs POSIX fork. The outputs take about 1.4 GiB per
cold build. Choose a new directory. The following commands start at
the repository root.

~~~sh
p=.venv/bin/python
d=review/spectral-reconstruction
w=tmp/spectral-reconstruction/external
"$p" -B -m pytest -q -p no:cacheprovider "$d"
"$p" -B "$d/verify.py"
"$p" -B "$d/rebuild.py" --out "$w" --jobs 28
~~~

The small audit checks saved digests, ledger arithmetic, derivative
inequalities, band and block interfaces. Regenerating the enclosures
requires the third command. It copies the new producer sources and
[the raw RT table](../../output/verification/inputs/rt/RefAplusB.dat.xz)
into a new tree, invokes fresh Python processes there with user site
packages and Python environment variables disabled, then compares the
outputs to the records here. This isolates the input tree by construction.
The process retains normal operating-system file access. The receipt pins the
compressed input and the input readers check its decompressed digest.
Large binary arrays and the per-column log are regenerated locally.

To repeat the **optional** comparisons as part of the cold run, append
the following option to the rebuild command, using a directory containing
the earlier spatial.npy, spatial_tail.npy, temporal.npy and blocks.bin.

~~~sh
--previous tmp/spectral-independent
~~~

The original files are opened only after all five new computations.
The [receipt](receipt.json) includes these comparisons. The identical
source polynomial and the ordered-matrix witnesses allow the earlier
gain argument to retain its original constants. The generated binary
files themselves need not have the same encoding as the old Grams.

## Boundary of this result

This is a new implementation of the estimates in the
[Stage 2 spectral section](../../paper/four_stage_review/spectrum.tex).
The field equations, coordinate definitions, projection conventions
and mathematical identities are shared. It assumes the [Stage 1
existence and weighted correction](../rt-independent/README.md),
the phase and parity conventions and the [fixed-clock optical
identification](../../output/verification/reduced/continuum_source.md).
The arithmetic relies on Python, FLINT/Arb, checked NumPy integer
operations, binary decoding and the host system. The rational strip
and temporal comparison do not use FLINT. The matrix and real-ball
computations share a backend with the earlier verification.

The result addresses the high and panel estimates and the finite block
data. It leaves the trial calculation, subsequent contour and gain
maximization, spectral and gauge arguments, and Stages 3 and 4 to
their respective proofs. It gives no unconditional certification of
Theorem 1.1.
