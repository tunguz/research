# Independent interval arithmetic audit across the four stages

**17 December 2026 · PASS_PRIMITIVES_CONDITIONAL**

I found no enclosure failure on the reviewed proof domains. The old
signed-product error is reproducible. The replacement multiplication
formulas passed a source-level check over every endpoint sign pattern
and the compiled routines passed independent integer comparisons.
Two other signed-input hazards surfaced outside the domains used by the
proof. Both have explicit reproducers below.

[Arithmetic arguments](proof.md) · [Combined receipt](receipt.json) ·
[Run the audit](audit.py) · [Boundary failures](diagnostics.json)

The reviewed workspace includes the five replacement verifiers at
`6ca2cbf1cdfeaba6daa124d201c97f29e948f560`, plus local trapping,
negative-side and paper supplements. A checkout of that commit alone
does not supply those additions. The receipt binds the working source
trees, including this audit's programs. No verifier, proof record,
published receipt or paper was changed for this review.

## What the old bug tells us

The control compiles the actual
[legacy source](../../plan/centre_cone/bondi_stage4_fast_null.cpp)
from Git both before and after the repair. It feeds the product to the
version's own containment predicate.

| Source | Computed endpoints for −2 × [1,2] | Accepted inside [−3.5,−2.5] |
|---|---|---|
| `9cac11a` | [−2,−4] | **Yes, incorrectly** |
| `4c82e37` | [−4,−2] | No |

The pre-fix negative scalar left the two stored endpoints in their
original order. Its containment test could then certify a false inclusion.
The diagnosis concerns the old `s4-osc-incoming` calculation. Its stored
enclosure and the historical 207-step success cannot be justified by
this audit. No affected legacy record has been regenerated here.

The [source inventory](audit.py) scans the seven verifier trees for
`fast_null` and `osc_incoming` and checks all 15 hashes in the
[nonlinear dependency manifest](../escape-independent/dependencies.json).
The only four listed inputs under `plan/` are the periodic residual,
quadratic profile, ray initial and refined mode proposals. The inventory
is a static check. It cannot rule out a dynamically constructed filename,
a copied constant, or a mathematical dependency by itself. See also the
[earlier review of the legacy graph](../four-stage-independent-2026-12-17/referees/arithmetic/FINDINGS.md).
No part of the old cold run is used as the arithmetic oracle.

## Evidence

Counts are per input suite. The same request run under four compiler
settings counts once. A predicate may bound an entire array. Counts of
different kinds should not be added as independent trials.

| Scope | Checks and outcome |
|---|---|
| [Stage 1](rt/README.md) · [results](rt/results.json) | Signed modular operations, 225,280 direct transform entries, centered reconstruction, 5,023 signed floors, all 36,612 weights, 319,529 equations in 18 sampled columns, long dot products, 400 exterior fixtures and 183,234 corner comparisons. |
| [Stages 2 and 3](linear/README.md) · [results](linear/results.json) | 136,296 predicates including 33 expected refusals. Both convolution backends, fixed-point temporal operations, 279,825 grid entries, 65,536 projection moments, all 1,350 axial moments, positive propagation and signed means. |
| [Multiplication formulas](signs.json) | 270 sign cases across 11 multiplication entry points in the active headers and annulus. All discharged by endpoint order and monotonicity. The same test flags precisely the six negative-scalar classes in the old overload. |
| [Native binary64](binary.json) | 2,205,106 requests across the three active headers, including 124,915 strictly negative scalar calls. Separate fixed-legacy control with 392,738 requests. All four builds agreed byte for byte. |
| [Shared ball layer](balls.json) | 256,303 checks at 19 precisions from 96 to 896 bits. Exact dyadic radii, signed arithmetic, exp, log, roots, angles, series, polynomials, DFTs, Gram products, determinants and inverses. |
| [Gauss–Legendre rules](gauss.json) | Independently isolated every node and verified every weight for degrees 640 and 520. All 1,160 pairs passed containment, uniqueness and ordering checks. |
| [Stage 4 consumers](calls/README.md) · [results](calls/receipt.json) | Signed packed polynomial residuals, phase and range kernels, 95,040 annulus inclusions, the separate dyadic interval class, twiddle factors, endpoint conversions and call-site restrictions. |
| [Serialization](serialization/README.md) · [results](serialization/results.json) | Both C++ printing formats, short JSON tokens, exact decimal and hexadecimal endpoints, signed bracketing, and upward scalar conversions. |
| [Supplementary arithmetic](supplements/README.md) · [results](supplements/results.json) | 19,858 predicates covering scalar estimates, periodic products, cosines, shape aliases, interpolation and outward conversion. |

The [symbolic check](signs.py) interprets the actual product bodies in a
small algebra of signed endpoints and maxima of upward-rounded corner
products. The [proof](proof.md) explains why its finite order test covers
the entire stated real domain given the rounding model. The independent
[binary64 reference](oracle.py) uses integers in units of the smallest
subnormal. It calls neither the production code nor an interval library.

| Active header | Requests | Finite normal responses | Explicit refusals | Exceptional flags rejected |
|---|---:|---:|---:|---:|
| [Released flow and trapping](../escape-independent/trapping/interval.hpp) | 751,772 | 636,393 | 91,989 | 23,390 |
| [Second trapping solver](../trapping-independent/range.hpp) | 664,003 | 573,631 | 64,341 | 26,031 |
| [Second negative solver](../negative-independent/bounds.hpp) | 789,331 | 655,914 | 109,470 | 23,947 |
| **Total** | **2,205,106** | **1,865,938** | **265,800** | **73,368** |

Normal responses include accepted subnormal and Boolean results. The
rejections are expected tests of domains, empty intersections, mode and
exception handling. Inputs include an exhaustive small interval lattice,
every finite exponent field, sign changes, neighboring binary64 values,
every knot of the second trapping exponential and both scalar orders where
available. For the native runs the code was compiled at Apple Clang 21
`-O3`, `-O0`, and `-O1` with UBSan, and at Clang 19.1.7 `-O3` through
Zig 0.14.1 with native linking. Unsafe fast-math compilation was rejected
on this setup. Both Clang versions used the same architecture.

Eight additional native mutations each provably excluded a true value.
Six still returned ordered intervals. Two sign-loss mutations of the
separate GMP decoders undercharged 246 and 248 comparisons respectively.
All mutations were confined to temporary copies. Inclusion of exact extrema
is what detects the false bounds. Equality to old output alone would miss
a shared error.

## Findings that matter for reuse

1. **Minimum signed integer.** NumPy absolute value on `int64` cannot
   represent the magnitude of −2⁶³. For the isolated input
   `[[-2**63],[1]]`, the Stage 2 peak helper returns 2⁻⁴² instead of
   2²¹. Its first difference also wraps. The production decoder bounds
   the input magnitudes strictly below 2⁵⁰, and even sixth differences
   stay below 2⁵⁶. The [range argument](linear/README.md) explains the
   stencil and norm guards. A reusable public entry point should reject
   the minimum before taking an absolute value.
2. **Negative fixed-format output.** Three helpers in the mass, dispersion
   and contour checks print −1/4 as −1.75 by combining a floor quotient
   with an unsigned remainder. The [caller review](supplements/README.md)
   found only nonnegative uses. For signed reuse, round the signed scaled
   integer in the requested direction, then format its sign and absolute
   magnitude separately.
3. **Short decimal endpoints.** Of 28,256 short floating tokens, 23,468
   differ as exact decimals from the binary64 numbers they encode.
   The discrepancies occur in both directions. Current readers reconstruct
   the binary64 or enclose it. An independent reader should preserve that
   convention. The [serialization analysis](serialization/README.md)
   distinguishes these tokens from records intended as exact decimals.

[diagnostics.py](diagnostics.py) reproduces the first two failures. They
are recorded separately from the successful in-domain checks. The sources
are left intact to preserve the objects under review.

## Reproduction

Run from the repository root with Git history covering the two historical
commits, the local verifier and supplement trees, both RT inputs, the
retained serialization samples, Python without `-O`, NumPy, python-flint,
Clang C++20 with UBSan, zlib, GMP and gmpxx. Use a little-endian LP64
platform. On the reviewed host the following command runs all nine suites
and the separate diagnostics.

```sh
.venv/bin/python -B review/interval-independent/audit.py \
  --gmp ../h3-ffmpeg \
  --zig tmp/interval-independent/toolchain/local/ziglang/zig \
  --compare
```

The GMP path is a local installation prefix. Set `GMP_PREFIX` or use
`--gmp` for a different installation. Omit both for default compiler search
paths. For a fresh environment omit `--compare` and point `--zig` at
a local Zig 0.14.1 executable, or omit `--zig` for the three native builds.
The optional secondary compiler used the macOS arm64 `ziglang==0.14.1`
wheel with SHA-256
`eae7d46746b8e80a4d1a8369b09f7a6aace973ee39207b1b63cfb6bb086e84dc`.
No compiler binary is included here.

The driver prints a new directory under `tmp/interval-independent/`.
Only `--compare` reads this directory's archived audit reports, after all
fresh checks. It requires exact agreement including environment metadata.
The source digests hash sorted maps of repository-relative file names to
SHA-256 hashes for C, C++, headers and Python in each listed tree. Report
digests hash parsed JSON. Both use key-sorted JSON with compact separators
and Python's default ASCII escaping. The driver checks the source inventory
again at the end. Use `--jobs 1` to run suites sequentially.

## Remaining assumptions

* Rounding mode, gradual underflow, compiler semantics, thread-local
  floating environments, integer widths and the C++ ABI remain assumptions.
  UBSan only checks paths executed under instrumentation.
* The oracle relies on Python integer arithmetic and the test harness.
  FLINT supplies the balls under test and their midpoint/radius extraction.
  The complete quadrature argument verifies the returned dyadics. General
  correctness of FLINT, GMP, NumPy, their bindings and the compiler has
  not been formally established.
* The arithmetic arguments assume validated sizes, signs, finite inputs,
  matching physical quantities for intersections and the caller restrictions
  documented in each section. An operation passing these checks does not
  prove a comparison lemma or the analytic hypotheses of a stage.
* This run did not independently recompute every inverse column, spectral
  panel, nonlinear path, trapping cell or historical enclosure. The full
  four-stage theorem retains its conditional review status.
