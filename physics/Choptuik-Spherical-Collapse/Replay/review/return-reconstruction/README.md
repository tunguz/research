# Stage 3. Independent reconstruction of the physical return

**18 December 2026 · PASS_STAGE3_RETURN_GIVEN_RT**

[Core certificate](certificate.json) · [Exact gains and event bounds](time/certificate.json) ·
[Second mesh](time/check.json) · [Section and collar](axis/certificate.json) ·
[Separate graph interface](graph.json) · [Fresh rebuild](isolate.py)

## Result

Let \(f\) be the true rising RT wave on the core \([0,1]\).
Prescribe the incoming generator and impose \(w_{\rm in}(0)=0\).
Use \(e=\max_{0\le j\le k}\|\partial_y^j(w_{\rm in}-f)\|_\infty\)
for \(k=1\) or \(2\). Assume the analytic echo, parity and the
weighted \(2^{-277}\) correction, with the physical chart and
the normalized Bondi equations specified in the proofs below.

**Every such input with \(e\le9.422\cdot10^{-10}\) has a unique
first falling turn.** The solution exists uniquely through \(T+.08\)
and this is its only positive-time central zero in that interval.
Here \(T\) is the physical log-radius half-period, about
\(1.72272620111391\). Throughout the interval
\((b-y)/(1-y)>.06976755\) for \(0\le y<1\).
For \(k=2\), the four-component box in the
[first-return manuscript](../../paper/choptuik_first_return_and_codim1_stability.tex)
holds through \(e=8.135\cdot10^{-10}\).

All upper and lower bounds in this table are strict. The slope is
\(|\partial_s n(s,0)|\) over both end windows, with opposite signs
at departure and arrival. The wave, slope-field and curvature errors
\(W,D,D_2\) are sup norms at common physical times through \(T+.08\).
The last column requires the input bound through order two.

| Upper bound on \(e\) | Turn-time error upper | Slope lower | \(W\) upper | \(D\) upper | \(D_2\) upper |
|---:|---:|---:|---:|---:|---:|
| \(10^{-10}\) | \(3.852\cdot10^{-6}\) | 15.5844 | .000213 | .03074 | 2.867 |
| \(4\cdot10^{-10}\) | \(1.541\cdot10^{-5}\) | 15.5374 | .000850 | .12293 | 11.468 |
| \(8.135\cdot10^{-10}\) | \(3.134\cdot10^{-5}\) | 15.47266 | .001727 | .25 | 23.322 |
| \(9.422\cdot10^{-10}\) | \(3.629\cdot10^{-5}\) | 15.45251 | .002 | .28955 | 27.012 |

The box requires \((U,W,D,D_2)<(.00005,.005,.25,25)\) with \(U\)
the primitive error in \(L^2\) after fixing the initial mean.
The largest row above is only a one-turn assertion. The next smaller
row also satisfies the box, timing and sign requirements of Theorem 6.
The two new sufficient radii improve on the [previously reported
radii](../retention-independent/return.md) of \(4\cdot10^{-10}\)
and \(3\cdot10^{-10}\), respectively. At those and the three other
earlier radii the verifier separately checks the printed targets,
including the numerical conclusions at the historical radii of
Theorems 1 and 6. No optimality assertion is made.

**All explicit radii concern a single turn on the core.** The
[Stage 3 graph theorem](../../paper/stage3_graph/stage3-graph.tex)
uses an existential neighborhood for repeated, normalized returns
on a larger interval. The graph does not require these enlarged
radii. The first-turn estimate uses no Stage 2 spectral results
and no Stage 4 dynamics.

## How to read the proof

1. [Axis, clock, jets and collar](axis/proof.md). A Fourier trace
   calculation and 587 closed leaves give the reference signs in
   physical time. The section determinant exceeds 12027.68957.
   Uniformly over the optical collar \([-10^{-12},0]\),
   \(J>3.03773393\) and \(|J_x|<200\). With one quarter of the
   input collar reserved, the output margin exceeds \(1.439588d\)
   for every \(0<d\le10^{-50}\).
2. [Nonlinear comparison](algebra/proof.md). A direct characteristic
   construction supplies existence and continuation, followed by
   the energy and derivative inequalities. An integral of pairwise
   differences replaces an apparent axis singularity by a bound
   with constant \(1/2\). The [identity certificate](algebra/certificate.json)
   records 65 exact Laurent polynomial checks.
3. [RT table to closed cells](proof.md). Fresh integer synthesis,
   error budgets and physical radial integration give all 14
   coefficients per phase slab. The fine grid covers 134,217,728
   rectangles. The coarser \(2048\times1024\) grid independently
   satisfies the earlier targets with the same implementation.
4. [Time propagation](time/proof.md). Signed diagonals and the actual
   ordering of partial phase cells retain guaranteed damping. The
   primary calculation uses a convex bound on waiting-time integrals.
   The [second calculation](time/audit.py) uses a shifted positive
   series at higher precision. It bounds all 170,840 fine-grid
   endpoint and peak coordinates and 21,380 coarse-grid coordinates
   within the primary enclosures. Both use the same fresh radial
   and axis inputs. Strict control through possible first contact
   closes the guard and proves the return.

## Independence and replay

Only two data files enter the primary build. They are the
[refined RT table](../../output/verification/inputs/rt/RefAplusB.dat.xz)
and the [degree-192 direction](../../plan/centre_cone/results/bondi_stage4_refined_mode.json).
Only the section projection needs the direction. The file name
reflects its historical use. The radial synthesis parses the RT
table itself. The axis calculation shares the independently
reconstructed [RT parser and phase locator](../trial-reconstruction/rays/build.py)
and [scalar interval operations](../turn-reconstruction/boundary/fixed.py)
with their [import helper](../turn-reconstruction/boundary/coefficients.py).
The earlier Stage 3 mathematical specifications set the definitions
and target inequalities. No original return program, generated phase
table, comparison slab, Stage 3 ledger or Stage 4 output enters the
calculation.

Use the repository root, Python 3.11 or later with POSIX fork,
and a little-endian C++20 compiler supporting signed 128-bit
integers and overflow traps. This run used CPython 3.12 and Apple
Clang. The core uses only the Python standard library and native
integer arithmetic. Floating point displays are diagnostic.

~~~sh
set -e
p=.venv/bin/python
b=review/return-reconstruction
w=$(mktemp -d)
"$p" -B -E -S "$b/isolate.py" --work "$w" --jobs 18
~~~

The [minimal replay](isolate.py) copies exactly 22 files including
the two inputs, sources and tests. It runs the child in that new
tree, then compares the five core reports to the pins in this folder.
It separates files by construction and does not impose an operating
system sandbox. To regenerate without reading pins, run
[rebuild.py](rebuild.py) directly with a new output directory.

~~~sh
"$p" -B -E -S "$b/rebuild.py" --out "$w/another" --jobs 12 --controls
~~~

The two runs with 18 and 12 workers gave byte-identical reports.
The main certificate binds the inputs, compiler flags, critical
sources, grid, slab and subordinate report digests. The time reports
also bind the complete schedules and traces. The large intermediate
files are regenerated under the chosen work directory.

The 33 controls include an independent all-mode integral diagnostic,
exact signed interval tests including negative scalars, cone jets by
endpoint polynomial derivatives and a nonzero synthetic field with
known derivatives. See [axis](axis/test_axis.py), [algebra](algebra/test_algebra.py),
[grid](test_grid.py) and [time](time/test_time.py).
A separate build with undefined-behavior checks also reproduced
both slab files byte for byte.

~~~sh
clang++ -std=c++20 -Wall -Wextra -O2 -fno-sanitize-recover=all \
  -fsanitize=undefined -pthread "$b/slabs.cpp" -o "$w/sanitized"
for m in check full
do
  "$w/sanitized" "$w/output/$m/synthesis.bin" 16 > "$w/$m.json"
  cmp "$w/$m.json" "$w/output/$m/slabs.json"
done
~~~

## Separate check of the graph hypotheses

[Interface program](graph.py) · [Recorded result](graph.json) ·
[Mutation checks](test_graph.py)

The [graph supplement](../../paper/stage3_graph/stage3-graph.tex)
separates reference geometry R from anchored spectral information H.
The core verification above supplies the numerical part of R. The
optional program checks the remaining numerical interfaces against the
[new Stage 2A chart](../trial-reconstruction/README.md), the associated
[129-slab transport](../turn-reconstruction/transport_bridge.py)
and the [new Stage 2B calculation](../gain-reconstruction/README.md).
This step consumes those separately reconstructed results as premises.
Their underlying implementations and mathematical assumptions, including
the finite spectral work using FLINT, are additional dependencies here.

The checks match the trial direction, anchor and RT reference across
the runs. In particular the optical phase, period, scale and dilation
from the new axis enclosures lie inside the corresponding chart bounds.
The trial norm and anchor pairing meet the \(10^{-18}\) normalization
hypotheses, the ordinary residual is below \(6.104\cdot10^{-16}\)
and the signed circle feedback is below .313. Together with
the Stage 2B continuum proof, the count of 78 inside and 3 outside
gives exterior rank three. The growing multiplier satisfies
\(100<\mu<101\), with \(\|\Lambda\|<57.577\) and
\(\|D_{\rm tr}-v\|_H<1.800\cdot10^{-17}\).

For clarity the [physical gauge calculation](../../paper/stage3_graph/spectral.tex)
gives \(P_*a=a\) and
\(P_*v_b=\rho^{-1}v_b+(\rho^{-1}-1)a\). Apply
\(\Lambda\mathcal J_0\) to these relations. Since its eigenvalue
\(\mu\) differs from both \(1\) and \(\rho^{-1}\), it annihilates
first \(a\), then \(v_b\). Thus subtracting the two gauge corrections
in \(Z=W_1-c_a a-c_b v_b\) leaves
\[
 \eta=\Lambda D_{\rm tr},\qquad
 |\eta-1|\le\|\Lambda\|\,\|D_{\rm tr}-v\|_H
 <1.037\cdot10^{-15}.
\]
The last comparison multiplies the full reported bounds.
This supplies transversality conditional on the gauge and operator
identifications. The nonlinear graph construction, regularity and
converse retention arguments remain mathematical proofs requiring
review. No formal verification of these arguments or unconditional
certification of the four-stage theorem is claimed.

To reproduce this optional check from existing independent Stage 2
runs, set the trial and gain paths to their working directories. The
trial directory must include the defect and transport results. The
commands below use the locations of the runs checked on 18 December.

~~~sh
trial=tmp/turn-reconstruction/all/trial
gain=tmp/gain-reconstruction/cold
axis="$w/output/axis/certificate.json"
"$p" -E -B -S "$b/graph.py" --axis "$axis" --trial "$trial" --gain "$gain" --out "$w/graph.json"
cmp "$b/graph.json" "$w/graph.json"
"$p" -E -B -S "$b/test_graph.py" --axis "$axis" --trial "$trial" --gain "$gain"
~~~

The baseline and 11 in-memory rejection controls passed. The controls
perturb values after parsing, keeping file digests unchanged. They
test the mathematical comparisons separately from the hash checks.
For a new Stage 2 build, use the [documented proposal
inputs](../trial-reconstruction/README.md) and
[gain environment](../gain-reconstruction/README.md) and create the
two directories as follows before running the interface commands.

~~~sh
trial="$w/new-trial"
gain="$w/new-gain"
"$p" -E -B -S review/trial-reconstruction/verify.py --jobs 8 --out "$trial"
"$p" -E -B -S review/trial-independent/defects.py --backend decimal --workers 8 --output "$trial/defects.json"
"$p" -E -B review/trial-independent/transport.py --grid 1024 --defects "$trial/defects.json" --output "$trial/transport.json"
"$p" -E -B review/gain-reconstruction/rebuild.py --jobs 16 --out "$gain"
~~~
