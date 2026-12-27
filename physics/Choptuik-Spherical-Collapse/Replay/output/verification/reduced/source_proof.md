# Independent sources, trial and phase for the reduced proof

**16 December 2026. Conditional computer-assisted result.**
[Combined record](source_proof.json) · [Checker](source_proof.py) ·
[Interface tests](../../../tests/test_reduced_source_proof.py) · [Original reduced proof](README.md)

The raw RT tables and the signed density proposals suffice to recover the
numerical source, trial and phase inputs to the [finite comparison](spectral_kernel.md),
given the [RT correction theorem](rt_proof.md), the continuum identities and the checked
trajectory errors. The full run also recalculates the finite winding, the
high-mode comparison, the causal columns and the dominant line. The original
[reduced result](report.json) and [kernel inventory](kernels.json) retain
their earlier bounds.

| Uniform upper bound | Earlier allowance | Independent result |
|---|---:|---:|
| [Continuous source error](spatial_source.md) on \(V_{16}\) | .00000507133 | .000001491868 |
| \(V_{32}\) | .00000511596 | .000001491869 |
| \(V_{48}\) | .00000517998 | .000001491869 |
| \(V_{64}\) | .00029508987 | .000188281 |
| \(V_{80}\) | .02787655778 | .018734477 |
| [Whole optical source](high_source.md), \(L^2(dx)\to H\) | 210.713256577 | 180.956 |
| High input \(H\to H\) | .150048597 | .119365 |
| High source logarithmic norm | .028232744 | .019180 |
| [Trial residual](trial_source.md) in \(H\) | \(6.455\,10^{-16}\) | \(6.206\,10^{-16}\) |
| [Optical phase displacement](phase_source.md) | \(2\,10^{-13}\) | \(1.762\,10^{-13}\) |
| Launch conversion \(H\to\) weighted sup norm | 106 | 104.484 |

## Where the simplifications enter

**Spatial time cover.** For each prefix the [radial program](spatial_source.py)
subtracts the exact binary comparison matrix before estimating the full
radial error. This works on the original grid of 1,024 phases, including
all 81 columns at each phase. It also works on the 512 even-indexed
phases alone. On the smaller set the bounds for \(V_{48},V_{64},V_{80}\)
are respectively .000002213651, .000285531 and .027066528. These meet the
original requirements. The sharper numbers above use the full set.

The [strip proof](strip_source.md) constructs a holomorphic surrogate
of width .60 from two fields, including an explicit normalization of
the metric. The unknown true correction is charged separately at real
time. For \(M<3.911\,10^{33}\), discrepancy \(D<1.611\,10^{-47}\) and
\(n\) retained spatial knots, write
\[
 b_k=D+2M e^{-.60(k+1)}/(1-e^{-.60}),\qquad
 \epsilon_d=b+b_k+\frac{e_d+a+b_k}{\cos(\pi k/n)}.
\]
Here \(e_d\) is the maximum of the reconstructed knot bounds.
\(a,b\) are the nodal and whole-phase costs of the
[degree-100 Fourier comparison](spectral_kernel.md#inputs-and-arithmetic)
against the binary piecewise quadratic. Its integer calculation uses
all 4,097 matrices and 2,048 derivative nodes on either spatial grid.
The cosine bound follows by the scalar Bernstein inequality applied to
a real norming functional at a maximum. Each integer \(100\le k<n/2\)
gives a valid estimate. The chosen cutoffs are 164, 164, 164, 156, 148
on the full grid and 161, 161, 161, 153, 145 on the shorter grid.

**High modes.** The [high-source proof](high_source.md) uses one projected
Hardy kernel both for the norm and for the real energy form. The signed
energy identity integrates by parts before interval evaluation. No second
primitive comparison or separate first-derivative energy calculation is
needed. The same 393,216 closed phase-radius cells give all three bounds.
The 128-bit and 176-bit main passes agree at the displayed precision.
Since \(|f(x)|^2\le(1+x)\|f\|_H^2\), the whole bound implies
\(\|N\|_{H\to H}<221.625<259\).

**Trial and launch.** The [phase proof](phase_source.md) isolates the rising
turn, integrates the cone clock and verifies the full background sign and
slope windows on 16,384 cells. Its phase, duration and radial factor are
contained in the corresponding [trial enclosures](trial_source.json).
The trial calculation runs both with its own locator and with the hull
including the independent phase. Its direct physical launch bounds
\(1.333\,10^{-40}\) and \(1.026\,10^{-35}\) supply the wave and derivative
allowances before applying the dual comparison. A separate polygon
calculation verifies the [weighted launch conversion](trial_source.md#weighted-launch-embedding).

The signed response uses the first [dual trajectory](dual_kernel.md)
only. The published terminal caps give \(6.455\,10^{-16}\) and the
actual verified first row gives \(6.206\,10^{-16}\).
The normalized trial obeys \(\|D\|_H<1+2.84\,10^{-20}\) and
\(|\ell D-1|<7.978\,10^{-30}\). Thus a common normalization
allowance \(10^{-18}\) suffices. The second trajectory is used only
conditionally for [entry](entry.md). The physical slope cost of the
difference is below .019229. The [small return clock](phase_source.md#3-moving-the-small-positive-return)
uses the integrated density equation to enclose the derivative of the
mean and puts the displacement per unit amplitude in
\([-.795493,-.795414]\). It uses the previously checked positive
propagation envelopes on the entire last slab.

## Consequences for the two spectral arguments

Use the [weighted Gram enclosures](spectral_kernel.grams.gz) of the same
comparison matrices. The checker verifies the RT parameters, period,
radial factor, sampled source, ordering of knots and anchor direction.
It uses the three largest prefixes on the full grid, with unrounded
outward bounds from the calculations above.

* On the inner circle the high-energy rate
  \(.045+\nu/2-\mathrm{high\ energy}\) exceeds .10997385.
  The 256-arc calculation gives winding \(78\pm.000081\) and the
  high-mode feedback is below .487375, previously .822788.
  The [operator transfer](operator_transfer.md) therefore leaves three
  exterior dimensions. Identification of two gauge lines is analytic.
* The causal comparison uses the high-input norm and needs no inner
  count or logarithmic-norm estimate. It gives feedback below .161819,
  previously .246626. Retain the conservative phase time, full-source
  and projection allowances \(2\,10^{-13},259,4\,10^{-6}\).
  Upper bounds on the complete row and the two projected rows are
  \[
   (1967.33,\ 740.90),\qquad
   \begin{pmatrix}43.82&179.64\\ .951&8.638\end{pmatrix}.
  \]
  The [dominant-line argument](dominant.md) gives complementary radius
  below 48.15, multiplier error below \(5.50\,10^{-14}\) and tangent
  error below \(2.62\,10^{-17}\).

The conditional multiplier and log-slope intervals are
\[
\begin{aligned}
100.15346556405213974910 &\le \mu \le 100.15346556405224974911,\\
0.37396071601257403408 &\le T/\log\mu \le 0.37396071601257412325 .
\end{aligned}
\]
Both are strictly inside the earlier intervals. Substituting the new
bounds into the [positive-family conversion](verify.py) preserves
\(.00075\le M_f/(R_0p^\gamma)\le1.4\,10^{11}\) under the same
entry, trapping, annulus and exterior hypotheses.

## Replay

From the repository root use the project Python environment with
python-flint, NumPy and SciPy. The aggregate can use the
[compressed RT data](../inputs/rt/README.md) when the unpacked
copy is absent. It checks the uncompressed digest. The default
scratch file is tmp/reduced-spatial-source/pullback.json.

~~~sh
.venv/bin/python -B output/verification/reduced/source_proof.py --rebuild --workers 14
.venv/bin/python -B output/verification/reduced/source_proof.py --half --workers 10
.venv/bin/python -B output/verification/reduced/source_proof.py --workers 6
.venv/bin/python -B output/verification/reduced/source_proof.py --check
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced*.py tests/test_bondi_dilation*.py tests/test_hypothesis_b_checks.py
~~~

1. The full rebuild recovers the RT pullback, checks each proposed
   spatial shift with new integer matrices and congruences, reconstructs
   the strip and the integer Fourier fit, and repeats the high, trial,
   embedding and phase calculations. It checks the old pointwise budgets
   as a separate comparison and recomputes every contour arc. Add
   **--write** to save the combined record. The [radial program](spatial_source.py)
   can also propose new shifts without the saved ledger.
2. The shorter spatial proof computes fresh shifts at 512 knots from
   the RT data and comparison matrices. It reads neither spatial ledger
   nor legacy spatial logs. The initial DFT still produces all phases.
   This command proves the five original continuous ceilings only.
3. The default command uses saved source records and recalculates the
   embedding, reset, contour and scalar implications.
4. **--check** verifies the combined digest and rechecks the recorded
   inequalities, knot order, reset arithmetic and downstream comparisons.
   It reuses the saved arc and embedding estimates. An inspection does
   not establish the underlying polynomial or interval computations.

The full source command reuses independently verified panel Grams and
trajectory bounds. To regenerate those first see the
[panel replay](spectral_kernel.md#scope-and-replay) and
[transport replay](kernels.md#reproduction). Equality of a digest
checks identity only. A software change can alter a last digit or a
proposal. Review any changed enclosures before replacing a digest.

## Remaining assumptions

The separate [RT proof](rt_proof.md) supplies existence, the weighted
\(2^{-277}\) allowance, parity and the background chart. Its optional
handoff checks the downstream phase constants and this report's digest.
The [continuum proof](continuum_proof.md) derives the perturbed evolution
and regularity, spectral comparison, gauge identities and moving-label
graph. It also supplies a separate [first-turn bound](continuum_return.md).
The finite-amplitude physical wave, trapping and exterior proofs remain
separate. The arithmetic relies on Python integers, FLINT and Arb
enclosures and the previously specified [transport arithmetic](machine_kernel.md).
These checks give a conditional result for the stated positive family.
They do not establish a two-sided global threshold theorem.
