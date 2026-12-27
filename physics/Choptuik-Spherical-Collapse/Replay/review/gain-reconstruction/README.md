# Stage 2B spectral gains and contour verification

**18 December 2026 · PASS_CONDITIONAL**

[Certificate](certificate.json) · [Upstream receipt](upstream.json) ·
[Gain rebuild receipt](receipt.json) · [Rebuild](rebuild.py) · [Small checks](verify.py)

This supplement addresses the remaining gain and contour estimates in
[the Stage 2B referee report, finding F2](../four-stage-independent-2026-12-17/referees/stage2b-spectral/FINDINGS.md).
It continues the [new source and block calculation](../spectral-reconstruction/README.md).
The computation starts with the refined RT dyadics and the 81 defining
integers of the anchor. No earlier spectral solver, finite matrix,
precomputed contour value or gain estimate enters the new finite calculation.

## Main conclusion

For the signed, fixed-duration optical return \(A\), the entire circle
\(|z|=0.9\) lies in the resolvent set under the analytical hypotheses
below. The exterior spectral rank is **three**, counted with algebraic
multiplicity. The numerical count is independent of the trial residual
and the gauge interpretation. The [continuum argument](closure/README.md)
explains the passage from finite to infinite dimension.

The new proof locates the maximum of each of the six **scalar comparison
bounds** exactly at \(z=+0.9\). It verifies 140 integer Bernstein
ordinates on one real interval. This replaces the angular grid for the
uniform estimate. We also independently verify the paper's allowance
for interpolation on 8,192 arcs.

| Observed degrees | Twisted bulk | Twisted trace | Causal bulk | Causal trace |
|---|---:|---:|---:|---:|
| 0–48 | 3891.287589339 | 20.615593160 | 141.044060152 | 10.324957449 |
| 49–64 | 12.585079947 | 18.975952297 | 6.890781713 | 10.494712249 |
| 65–80 | 7.521994921 | 22.140646122 | 5.437742797 | 16.546225716 |

The three forward observation norms are at most
\(146.903183654910,\ 0.792794624726,\ 0.783127154180\).
The forward endpoint estimates are

| Output projection | Initial evolution | Bulk control | Trace control |
|---|---:|---:|---:|
| Identity | 31.690312068069 | 45.358132188698 | 2.437215347626 |
| Complement of the anchor | 0.532735582906 | 8.820752235652 | 2.437215339734 |

Numbers here are outward rounded for display. Comparisons use the exact
rational endpoints in [gains.json](gains.json). These include the two
scalar weights. All **23** quantities pass the earlier unrounded
ceilings. The [post-run comparison](targets.json) also checks the
endpoint radii, six inflated interpolation gains, the deflated
determinant floor, model perturbation and Schur gap. All 34 comparisons
have strict margins.

## Proof and independent checks

1. [Finite calculation and uniform proof](proof.md). A binary tree
   propagates control covariances. A second traversal computes signed
   cross terms at all 256 cuts. Integer characteristic polynomials
   certify the nine norm bounds. A dyadic central determinant and
   adjugate, with a uniform perturbation estimate, enclose every
   coefficient for the true matrix. Exact arithmetic then proves
   \(\min|p|^2>1300.434826963502\) and the six ratio inequalities.
2. [Independent cyclic calculation](control/README.md). A different
   boundary equation at each cut gives 1,024 inversions across four
   twists. These cover every input-output block pair at those points
   without forming the mixed term. All 36 scalar contour checks and
   all six causal square checks agree. The uniform argument is in step 1.
3. [Exact count](count/README.md). Rational polygon winding of the
   reciprocal polynomial gives 78 inside and three outside for the
   finite comparison. An independent rounded-model argument checks
   the paper's Rouché and Schur reductions. The three isolated
   **finite** multipliers are diagnostic. Their brackets do not
   represent the true infinite-dimensional multipliers.
4. [Continuum and quantitative estimates](closure/README.md).
   Rational calculations verify the original inequalities and a
   strengthening using the signed high-mode energy, a time-dependent
   cutoff and a sharper matrix-power estimate. The stronger contour
   bound applies to \(H\), the complex anchored Hilbert space.

| Upper bound | Earlier source ceilings, new gains | Fresh unsigned source | Signed refinement |
|---|---:|---:|---:|
| Inner-circle feedback | .449987 | .415832 | **.312931** |
| Resolvent on the circle | 150,544,875 | 109,501,558 | **25,132,456** |
| Forward feedback | .112278 | .111601 | **.108837** |
| Return norm | 2008.706 | 2004.144 | **2001.794** |

In particular the interior spectral projection satisfies
\(\|A^jP_{\rm in}\|\le22{,}619{,}211(0.9)^j\).
Separately, with the trial residual and normalization estimates,
\[
 \|A^j-\mu^jv\Lambda\|\le200.033(40.857)^j,\qquad
 \|A^j\|\le257.610\,\mu^j\quad(j\ge0).
\]
The latter two estimates concern growth relative to the expanding
eigenvalue. Only the interior bound above gives absolute decay.

## Reproduction

Use the repository root and a fresh output directory. The recorded
environment is Python 3.12.16, python-flint 0.9.0, FLINT 3.6.0,
NumPy 2.5.5 and macOS arm64. The new finite calculation uses FLINT
integer and ball arithmetic. The scalar circle check, winding and
continuum arithmetic use the Python standard library. The separate
cyclic check uses POSIX fork with multiple workers.

~~~sh
p=.venv/bin/python
d=review/gain-reconstruction
w=tmp/gain-reconstruction/external
"$p" -B -m pytest -q -p no:cacheprovider "$d"
"$p" -B "$d/verify.py"
"$p" -B "$d/rebuild.py" --out "$w" --jobs 32
~~~

The small checker verifies hashes and repeats the exact scalar
calculations. The full rebuild first constructs the upstream sources,
panels and 256 blocks, then starts fresh Python processes for the gain
proof in a new tree with only the required files copied in. This is
file separation by construction. The operating system still permits
normal file access. Allow about 2 GiB of disk. To repeat only the
new gain work, give the rebuild command an existing independent
upstream directory with the optional argument
~~~sh
--upstream tmp/spectral-reconstruction/cold
~~~
The [upstream](upstream.json) and [gain](receipt.json) receipts record
the two successive runs. Starting with the RT table, the first run
regenerated 12 records in 5 minutes 16 seconds using 32 workers.
The second used those new inputs and regenerated nine records in
55 seconds. All 21 matched byte for byte. The two test suites together
passed 102 tests and eight subtests, including 42 tests in this
directory. The large binary inputs, intermediate
reductions and scratch arrays stay outside this supplement.
To check the earlier numerical thresholds after reconstruction, run

~~~sh
.venv/bin/python -B review/gain-reconstruction/verify.py \
  --prior review/spectral-independent/finite.json
~~~

## Scope and trust

The theorem here assumes the [Stage 1 RT existence and weighted
correction](../rt-independent/README.md), the [fixed-clock equations
and optical identification](../../output/verification/reduced/continuum_source.md),
the stated smoothness and derivative gain of the source, and the
mathematical validity of the [upstream enclosures](../spectral-reconstruction/README.md).
The multiplier, normalization and exponent refinements additionally
assume the [trial bounds](../trial-independent/README.md). Identifying
the two gauge dimensions requires the separate analytical gauge
identities. The computation shares Python, FLINT/Arb and the platform
with other checks. A cold rebuild checks reproducibility and does
not independently validate those libraries. This supplement concerns
Stage 2B. It does not certify the entire four-stage theorem.
