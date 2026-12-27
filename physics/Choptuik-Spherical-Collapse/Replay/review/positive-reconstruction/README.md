# Stage 4 positive comparisons and exterior estimates

**PASS_POSITIVE_GIVEN_UPSTREAM** · 18 December 2026

[Combined certificate](certificate.json) · [Proof supplement](proof.md) · [All 335 paths](paths.json) · [Trapping](crossing.json) · [Periodic exterior](periodic/proof.md) · [Mass estimate](cylinder/proof.md)

For the signed family of the review paper, the independent numerical
estimates give the following conditional bounds for every
\(0<p\le3.11\,10^{-90}\), with \(\gamma=T/\log\mu\).

\[
 .03010450\,p^\gamma < M_f/R_0 < 345755\,p^\gamma .
\]

The positive comparison covers the full phase interval. The proof
uses one quadratic majorant for the launch, an affine time speed on
each group, an adaptive trapping cover and a separate exterior estimate
starting four echoes earlier. The conditional conclusion includes
the analytic assumptions in [the supplement](proof.md). In particular,
identifying the mass on a finite cylinder with the final Bondi mass
requires a limiting theorem for each fixed family member.

## What the computation verified

| Quantity | Strict bound | Required by the earlier comparison |
|---|---:|---:|
| Fraction of new quadratic launch allowance | < .62 | < 1 |
| Terminal log-density error | < .000222 | < .000277 |
| Terminal momentum error | < .000175 | < .000262 |
| Density \(L\) | > .01661966 | > 1/61 |
| \(\lvert M/L^2\rvert\) | < 969 | < 979 |
| \(\lvert N\rvert\) | < 86.794 | < 88 |
| \(G\) | < 62.821 | < 67 |
| Marginal radius \(r_A/R_n\) | > .00411136 | > .004 for the improved calculation |
| Incident error relative to the first harmonic | < .000246 | < .00031 |
| Cylinder energy at launch | < .000159 | < .00018 |

The [entrance calculation](entry.py) bounds the required weighted
error coefficient for any phase upper endpoint \(X\) by
\(10^{-12}(.411+1.996X+2.981X^2)\).
The larger \(10^{-12}(1+2X+6X^2)\) is used throughout the sweeps.
All 47 former allowances fit strictly inside it. The two largest
terminal errors occur on different intervals, group 46 bins 7 and
5 respectively, numbering from zero. The maxima include the entire
last slab. [The path records](paths.json) store exact fractions.

All 59,647 distinct raw inputs were multiplied afresh. This gives
60,543 node occurrences and 423,801 residual charges on 6,727 phase
charts. The calculation covers 47 prefixes, 288 suffix bins, 46,572
slabs and 200,684 time strips. The fresh crossing proof then uses the
same 575 packet identities on 66 terminal patches to certify 992
adaptive leaves containing 4,329,504,330 accepted boxes.

The exterior reconstruction verifies all 3,391,488 contact ordinates
and 61 algebraic identities. The narrower initial strip uses less
than .21 additional travel time, with total travel below \(40T\).
The [periodic certificate](periodic/certificate.json) and
[cylinder certificate](cylinder/certificate.json) include both the
standard and strengthened calculations.

| Upper estimate using \(r_A>.004R_n\) | Energy ceiling | Upper coefficient of \(R_0p^\gamma\) |
|---|---:|---:|
| Standard launch and barrier | .009025 | 527440 |
| Same launch with revised barrier and moving boundary | .006661 | 390186 |
| Narrower start and revised barrier | .005898 | 345755 |

Each row closes a separate bootstrap with its own parameters.
The checks also recover 542130, 542124 and 534000 under the respective
weaker radius or projection assumptions. The tighter energy values
are computed with unrounded inputs. Substituting the displayed decimal
ceilings in the mass formula can lose the final digit of a bound.

## Reproduce from raw inputs

From the repository root use the checkout with the independent
reviews present. Restore the RT tables and raw trial inputs described
in the [one-turn guide](../turn-reconstruction/README.md) and
[illustrated release guide](../../output/pdf/four_stage_illustrated/ILLUSTRATED.md).
The positive calculation also uses the following inputs.

* The 25 positive fit nodes including zero under **tmp/stage4-late**,
  at indices \(151000000j\) for \(0\le j\le24\), each with
  **cut.json** and the 240 packets in subdirectory **1**.
* The raw **tmp/stage4-clock** directories 0 through 46, including
  half nodes where present.
* The four dyadic trial fields in
  [the periodic proposal](../../plan/centre_cone/results/bondi_stage4_periodic_residual.json.gz)
  and [the polygonal weight](../escape-independent/weight.json).

The tested system uses Python 3.12, NumPy, little-endian binary64,
POSIX fork, C++20 Clang with strict floating-point environment support,
signed 128-bit integers, zlib and 64-bit GMP with C++ bindings.
Allow roughly 14 GiB of scratch space beyond the restored proposals
per full run. Use a fresh destination, and keep the input files fixed
throughout. Set **--gmp PREFIX** for a nonstandard GMP installation.

~~~sh
set -e
p=.venv/bin/python
s=review/positive-reconstruction
w=$(mktemp -d)
"$p" -E -B -S "$s/rebuild.py" --out "$w/positive" --jobs 16 --controls --compare
~~~

The default build runs the [independent one-turn reconstruction](../turn-reconstruction/rebuild.py)
first. When a full one-turn tree has already been rebuilt, the following
starts at the raw positive nodes using its checked ingredients.

~~~sh
"$p" -E -B -S "$s/rebuild.py" --out "$w/next" --jobs 16 \
    --turn tmp/turn-reconstruction/all --controls --compare
~~~

**--compare** checks five issued outputs after successful calculation.
The [driver](rebuild.py) compiles native programs in the scratch
directory and uses subprocesses so each checker has its own module
search path. The printed floating-point diagnostics are for orientation.
Acceptance compares integers, fractions and directed endpoints.
The receipt binds the source files, the one-turn receipt and the
evidence streams. A matching digest alone does not certify a sweep.
For independent checking rerun the arithmetic, including the native
strip and crossing tests.

## Independence and checks

The reconstructed positive proofs use no original Stage 4 comparison,
trapping or exterior executable, no inherited ledger of node charges,
no previous path or leaf enclosures and no Arb or FLINT arithmetic.
The raw polynomials and polygonal norm are shared definitions. The
independent one-turn build also reads the older launch list to test its
own handoff. The positive proof computes its entrance from the two
tables **moving.json** and **templates/certificate.json**. Its optional
controls compare against the former allowances.

The new code shares the signed polynomial, Bernstein and differential
primitives of the [independent negative calculation](../negative-independent/README.md)
and runs the [independent interior solver](../trapping-independent/README.md)
with a fresh schedule. Thus a common error in those primitives could
affect both signs. The numerical theorem assumes the correctness of
the stated arithmetic model, compiler, libraries, parsing and file I/O.
These results concern the positive branch. They do not by themselves
certify the upstream RT, spectral and gauge assumptions or the
analytical regularity and global geometry of Theorem 1.1.

The recorded run used the already rebuilt one-turn tree. The positive
node calculation took about 9.6 minutes with 26 workers on the test
machine. From that fresh stream, independent reruns regenerated the
prices, ranges, comparison, crossings and exterior. Final sweeps with
24 and 16 workers agreed byte for byte on all five comparison outputs.
The [second periodic mesh](periodic/proof.md) doubled both angular
counts and the panel count and passed the same launch inequalities.

* [Proposal controls](controls.md) check all stencils and speeds,
  all 423,801 node-to-chart comparisons, exact Bernstein tests in
  441 cells, all nine prices in 176 selected charts and 4,752 rational
  residual probes. These probes supplement the continuum argument.
* [Sweep controls](test_sweep.py) check all 96,256 launch bounds and
  419,148 rounded prices against rational values, a flat variable-speed
  strip, a second exponential series, the entry majorant, and failures
  after corrupting clocks, guards, terminal data, spectral quantities
  or exterior interfaces.
* The 9 sweep tests, 9 [periodic tests](periodic/test_periodic.py),
  11 [cylinder tests](cylinder/test_cylinder.py) and 9
  [shared kernel tests](../negative-independent/test_kernel.py) passed.
  The latter cover the signed interval and differential arithmetic.
