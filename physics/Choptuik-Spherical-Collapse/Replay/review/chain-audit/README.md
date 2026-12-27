# Four-stage proof audit with the replacement implementations

**17 December 2026 · PASS_CONDITIONAL**

[Local audit receipt](receipt.json) · [File hashes](evidence.sha256) ·
[Inter-stage inequalities](joins.json) · [Independent exterior estimate](cylinder.json) ·
[Input provenance](witnesses.json) · [Reproduction](#reproduction)

## Verdict

I found **no remaining failure of a required bound or implication** in
the route below to the [main theorem](../../paper/four_stage_audit/paper.tex#L125).
This assessment uses the five independent packages in this workspace,
the revised auxiliary bounds below, and the [global proof supplement](global.md).
There is a genuine reproducibility failure in the older proof bundle.
The original manuscript and its receipt have not been changed.

For this one spherical family in the indicated normalization, the
argument gives the following conclusions, subject to the assumptions below.

* On the local physical section there is one expanding direction and
  a codimension-one \(C^1\) retention graph in \(C^2\) data.
  The graph neighborhood has no certified numerical size.
* In \([-3.39,3.11]\cdot10^{-90}\), the negative members disperse
  and are future causally geodesically complete. The zero member has
  unbounded central curvature in finite proper time and finite Bondi
  duration from the specified cone. Every earlier cone escapes.
  Positive members have a trapped sphere, a black-hole region and
  complete future null infinity.
* The two separate estimates of the mass imply the published
  \(.0219 < M_f/(R_0p^\gamma)<559000\). The extra checks here give
  \(.02510 < M_f/(R_0p^\gamma)<542130\). The outward interval
  \([.373960716012574048787209,.373960716012574108540519]\)
  for \(T/\log\mu\) is inside the paper's interval.
  A bounded positive coefficient gives the logarithmic limit as
  \(p\downarrow0\). It does not prove a limiting coefficient or a
  periodic profile. This result does not establish universality across
  families, nonspherical stability or visibility of the singularity.

## Findings that affect use of the proof

| Finding | Consequence and disposition |
|---|---|
| Two auxiliary estimates at [global.tex, lines 86–88](../../paper/four_stage_audit/global.tex#L86) are too strong to infer directly from the replacement records. | The minimum certified radius ratio is about .01055762036 in group 0, bin 0. The largest derivative charge is about .7931566331 in group 3, bin 0. Use \(.01055762<R_w/R_c<.04865819\) and \(R_w\Vert h_r\Vert_\infty<.79316\) in place of .01058235 and .793065. This concerns the widths of the boxes. No violation by the true wave has been shown. The core still gives \(\sup\lvert Q\rvert<.1087528\), and the prescribed exterior gives the required complete bound .35. See [Stage 4](stage4.md). |
| All 288 positive tiles have a recorded miss on the additional **negative** strip test. | The comparison cannot certify those strips there. The positive branch needs them only through \(i=n-4\), before these tiles begin. It uses the exterior cylinder argument thereafter. Every one of the 112 negative tiles must pass this test and does. Rejected attempts are retried from the last accepted state. |
| Two arguments behind the identification with the maximal Cauchy development were too abbreviated in the release. | [The supplement](global.md) derives smooth uniqueness at the regular center and across zero outgoing expansion, extends rotations by geometric uniqueness, and explains both inclusions. The coupled smooth Cauchy theorem is still an external input. This matters for all three claims about spacelike evolution. |
| H2 includes graph and derivative estimates. Reading the hypothesis as a black box risks assuming the local conclusion. | [The graph proof](../retention-independent/graph.md) starts with the unreduced spectral count, proves the gauge identities, uses one derivative of loss and solves in two spaces. Its capture and converse arguments are essential. Stage 4 uses the linear bounds and its own nonlinear induction. It never imports a graph radius. |
| The auxiliary zero and first passes have maxima in stdout outside the component receipt. An intersection with \([0,10^{100}]\) needs justification. | [The arithmetic audit](arithmetic.md) gives an independent bound \(d<8820\) for these passes. [The collector](replay.py) additionally requires and records both sets of fresh maxima. |
| Rounded report fields cannot always be recombined at their last digit. | Recombining the printed cylinder ingredients exceeds the separately printed energy ceiling by between \(2\) and \(3\) units of \(10^{-24}\). [The producer](../escape-independent/exterior/mass.py#L156) computes the ceiling before formatting. [The audit](joins.py) proves both comparisons by squaring, adds three units and still gets a mass coefficient below 542124. The separate rational calculation gives the more conservative 542130. |
| The old 207-step recipe failed at step 139 after a signed interval product was fixed. | Keep the legacy oscillatory incoming record and the other affected kernels outside the evidence. This audit did not rerun or repair that recipe. The new producers use a different arithmetic implementation. The [earlier diagnosis](../four-stage-independent-2026-12-16/REPORT.md) still stands. |

## What was checked

The computation was repeated from the current independent sources and
untrusted numerical proposals. The full runs were compared against the
stored independent reports. Checks here use the stored reports only
where the fresh evidence matches. Each proof has a different comparison
with the earlier literature or code, so equal historical mesh sizes,
individual prices and iteration counts are not claims of this audit.

| Obligation | Fresh calculation | Additional checks and material qualification |
|---|---|---|
| [H1 and Stage 1](stage1.md) | [RT](../rt-independent/README.md) from two dyadic tables. Full residual with 22 primes, 34,887 primary and 2,925 sharp inverse columns, 8,569 exterior rectangles, geometry and optical clock. Six JSON reports and two unpacked integer arrays agree. | [Transport](transport.py) checks the opposite tiling order, far and omitted tails, and 15 exact direct solves. [Joint contraction](joins.py) gives a ratio below .006693 of \(2^{-277}\), hence a joint correction below \(2^{-284}\) in the endpoint norm. Width is lost only in the constraint argument. |
| [H2 and Stage 2](stage2.md) | All six [trial](../trial-independent/README.md) and six [spectral](../spectral-independent/README.md) reports and the build receipt match, including the true phase, physical trial, infinite complement and 256 evolution blocks. | [Independent count](contour.py) uses five real brackets and a two-root disk with Rouché. Residual below \(6.104\cdot10^{-16}\) versus \(6.206\cdot10^{-16}\). The count is three exterior dimensions *before* removal of the two gauge lines. It does not use the graph. |
| [H2 and Stage 3](stage3.md) | [Section and retention](../retention-independent/README.md) at two resolutions. All five reports and the receipt agree. The 225 integral modes overlap. | [Alternative propagation](section.py) uses a rational inverse power instead of the component Taylor approximation. It recovers the return bound at radius \(4\cdot10^{-10}\), the section jets, orientation and both endpoint margins. |
| [H3 and Stage 4](stage4.md) | [Nonlinear comparison](../escape-independent/README.md) from 95,020 ordinary nodes, 645 shape nodes and 33 cut templates. All 673,155 ordinary charges and 4,515 shape charges rebuilt. All signed transfers, 400 paths, 994 trapping leaves and 3,391,488 contact coefficients checked. | [Closed covers and trapping](leaves.py) recomputes the lower mass bound by a hundredth-power comparison. [Cylinder](cylinder.py) separately bounds incident radiation and the projected response using rational arithmetic. It starts from the reconstructed exterior face and residual estimates. |
| [H4 and global consequences](global.md) | [Symbolic checks](flux.py) on null constraints, the earlier end, Raychaudhuri, the wedge and projection identities and the cleared contact polynomial. [Rational checks](joins.py) on the spacelike end, time and curvature bounds. | The continuation, parity, exhaustion, barrier, geodesic, decay and time-average arguments require hand reasoning. Equality of final cylinder and Bondi masses uses a spatial majorant for each fixed member, before restoring the uniform scaling. The ADM excess is excluded from the future mass. |

The component tests passed in counts 55, 72, 39 and 60, for a total
of 226. All [11 additional negative controls](test_audit.py) passed.
The [native arithmetic probe](rounding.py) compared 6,084 interval
pairs against exact fractions and checked 13,916 binary64 decimal
round trips. These are targeted controls. They cannot establish
compiler correctness or exhaustive correctness of interval routines.

## Dependencies and scope

The base repository commit is 4c82e370b0a9ddbd33b2043fd07682d4af448a08.
The five replacement implementations and this review are additional
workspace material. The commit alone is insufficient to reproduce them.
[The inventory](evidence.sha256) pins the independent code, reports,
review, manuscript sources, mathematical notes and input manifests.
It binds the audited snapshot locally. A hash alone cannot authenticate
a program's execution.

1. The coarse and refined dyadic polynomials are the only numerical
   inputs to the isolated RT construction. [The bridge](../rt-independent/bridge.py)
   and [joins.py](joins.py) check the same refined reference, error
   allowance, time, scale, gauge and interval containment. The RT scalar
   parameter is called \(\nu\) downstream, whereas \(\mu\) there is the
   unstable multiplier. The scalar and metric half-return conventions
   matter for the exponent.
2. The independent packages share code and inputs with one another.
   Stage 2 uses the mode, the normalization anchor and the 645 raw
   stencil files. Stage 3 imports two helpers and the spectral report.
   Stage 4 stages [15 inputs](../escape-independent/dependencies.json),
   including five earlier helpers and five reports, plus 95,698
   individual proposal links. It uses the specified weight knots.
   The provenance of a proposed polynomial does not prove its accuracy.
   The new residual, jump and comparison bounds do that work.
   The original search is unnecessary. The staging exercise checks
   declared file dependencies and is not an operating-system sandbox.
3. [The archive comparison](witnesses.py) checked both RT tables against
   the pinned local source tarball and every staged proposal against
   four locally available release ZIPs. [The collector](replay.py)
   independently links all fresh nodal payload hashes, the 33 cut
   hashes and the 645 shared trial hashes to that same list. The four tracked
   proposal files and both RT inputs also match the base checkout.
   The ZIPs and tarball were not downloaded anew. This is a provenance check,
   separate from the inequalities.
4. Use the quantitative taper, \(n\ge44,\ i=n-4,\ C=3000,\ V=2\cdot10^{17}\)
   for the positive launch. The spacelike end uses \(V_0=1024\).
   The older \(n\ge96\), \(n-10\), .00043 and 652000 estimates
   cannot be substituted. The minimum \(n=44\) is attained at the
   two outer endpoints, with index-43 clearances exceeding
   \(1.55\cdot10^{-9}\) and \(2.93\cdot10^{-7}\). There is no finite
   upper bound on the index near zero.
5. Trust remains in the mathematics, the identification of code with
   formulas, the compiler and ABI, directed binary64 arithmetic with
   gradual underflow, integer and interval libraries including GMP and
   FLINT/Arb where used, plus the interpreter and symbolic routines.
   Floating proposals in the RT inverse are subsequently bounded by
   integer checks. They can be platform dependent. The analytic
   arguments have neither been formally verified nor peer reviewed.

### Crosswalk to the previous audit

The [213-row list](../four-stage-independent-2026-12-16/obligations.csv)
is a scope index. The mapping below concerns proof roles. It does not
award a new pass to each old implementation or exploratory calculation.

| Earlier rows | Treatment here |
|---|---|
| S1, S2, S3, E0 and E2, N and X | Replaced numerical route and analytic reviews for Stages 1–3. The true-turn method bypasses the binary-cut transfer. |
| S4a, P1, H-1 through H-6, S-1 | Actual signed family, same charts and direction, uniform induction, full physical reset, initial cone and closed joins. |
| S4b, S4c, H-7 and H-8 | Replacement trapping atlas, flux signs, exterior comparison, projection and limiting mass. Historical 863-leaf run and unused entropy alternative are outside the route. |
| S4d, A, H-9 through H-12 | Weakened S4d.2b, negative cut and exterior, critical solution, spacelike data and both Cauchy inclusions. |
| B.1, B.2, B.4, L3 | Exponent, half-period convention, window and margins. Bibliographic metadata in B.3 and priority claims were not re-audited. |
| A1, K1–K2, R8–R11, F1–F2 | Replacement arithmetic, dependency separation, recomputation, provenance and negative controls. The historical R10 failure remains. No claim of recreating the proposal search in R11. |
| R1–R7, E1, L1–L2, HP1 | Historical release audits and diagnostic solvers only. No logical reliance on them. |

## Reproduction

Run from the repository root using a populated raw proposal tree.
The recorded setup used arm64, Apple clang 21, C++20, CPython 3.12.16,
python-flint 0.9.0 with FLINT 3.6.0, SymPy 1.14.0, NumPy 2.5.5,
SciPy 1.18.1, pytest and GMP with C++ headers. See the
[RT resource estimates](../rt-independent/README.md#reproduction)
for the dense calculation. Set GMP_PREFIX to the GMP installation
prefix if necessary. Use an unused scratch path for a new run.

~~~sh
# Check the snapshot, saved interfaces, independent scalar and symbolic checks, and controls.
.venv/bin/python -B -S review/chain-audit/replay.py

# Repeat the independent numerical proofs, tests and comparisons.
.venv/bin/python -B -S review/chain-audit/replay.py --new tmp/new-chain-audit --workers 28

# Recheck a completed local run, including its retained streams and logs.
.venv/bin/python -B -S review/chain-audit/replay.py --collect tmp/chain-audit

# Optional provenance test using local copies of the release and RT archives.
.venv/bin/python -B -S review/chain-audit/witnesses.py
~~~

For a different archive location use the provenance checker's
--assets and --rt options. The original run overlapped the Stage 4
calculation with Stages 2, 3 and 1 in sequence. The reproduction
driver runs sequentially to reduce peak memory. It uses the same
component drivers, with no reuse of Stage 4 products. An existing
scratch directory is evidence only in a trusted local setting.
The strongest reproducibility test here is a fresh run. The default
mode does not repeat the large enclosures. The optional --write
flag issues local hashes and a receipt after collection and is
unnecessary for verification.
