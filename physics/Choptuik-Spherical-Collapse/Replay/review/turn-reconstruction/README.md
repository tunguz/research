# Stage 4 · independent one-turn reconstruction

[Combined certificate](certificate.json) · [Proof supplement](proof.md) ·
[Fresh build](rebuild.py) · [Interface checks](chain.py) ·
[Induction](induction.json) · [All 61 transfers](handoff.json)

The window, boundary and reset estimates of the
[Stage 4 transfer argument](../../paper/stage4_transfer/README.md) pass
with independent interval calculations. Under the premises below the
family reaches the proposed entry budgets on both signs, uniformly as
the nonzero parameter tends to zero. This is a certificate for the
**one-turn numerical implications**. It ends at the signed launches.

| Calculation | Verified strict bound | Where to inspect |
|---|---:|---|
| Weighted trial and quadratic profiles | \(3.082383,\ .191021\) | [Physical profiles](profiles.json) |
| Physical derivative of signed trial defect | \(2.304\cdot10^{-13}\) | [Chart and slope](profiles.py) |
| Frozen weighted homogeneous response | \(1350.309\) | [Base comparison](flow.json) |
| Corrected pure forcing in log density and momentum | \(4.057\cdot10^{-8}t^2\) for \(t\ne0\) | [Seven sweeps](flow.py) |
| All-phase periodic discrepancies, four fields | \(1.963\cdot10^{-14}\) | [Boundary proof](boundary/README.md) |
| Initial Bondi mass | \(.152158\) | [Boundary certificate](boundary/certificate.json) |
| Weighted nominal quadratic quotient | \(4.151\), required \(52.732\) | [Window proof](window/README.md) |
| Including forced error | \(4.153\), required \(53\) | [Window certificate](window/certificate.json) |
| \(E_{n-5}\), both signs | \(.001632\) | [Induction](induction.json) |
| Full predecessor nominal weighted error | \(6.431\cdot10^{-13}\) | [Template proof](templates/README.md) |
| Both signed nominal weighted errors | \(9.741\cdot10^{-24}\) | [Template certificate](templates/certificate.json) |
| Predecessor and signed homogeneous gains | \(1353.323,\ 1386.799,\ 1384.109\) | [Moving sections](moving.json) |
| Positive and negative budget fractions | \(.578712,\ .586155\) | [Individual groups](handoff.json) |
| Fraction of \(6\cdot10^{-12}(1+x+x^2)\) at each group upper endpoint | \(.508863\) | [Alternative budget](proof.md) |

All values in this table are ceilings. In particular the tighter
quadratic estimate is an upper bound for a normalized error on a closed
domain. The four predecessor
steps still start with the paper's .015 allowance, leaving them
independent of the improvement from .00730 to .001632.

## What is independent

The new code for the three requested enclosures uses integer intervals,
exact fractions, bounded polynomial series, and signed integer
convolutions. No Arb, Acb or FLINT call, legacy window, boundary or
reset code, ledger of nodal charges, or previous output of those
checkers is needed. The raw dyadics and polynomial proposals define
functions whose errors are to be proved. The prescribed
[weight](../escape-independent/weight.json) defines a norm and
[launch allowances](../escape-independent/flow/launches.json) define
the final tests. Neither file supplies a proof of an inequality.

The build reruns three previously independent numerical components.

* The [new Stage 2A chart](../trial-reconstruction/README.md) supplies
  the RT ray calculus and checks the physical launch.
* The [integer transport proof](../trial-independent/transport.md) supplies
  a separate base and first-variation comparison. Only its defect,
  range and comparison programs are used, with decimal integer packing.
  The [join](transport_bridge.py) checks the initial faces, all packet
  identities, dual scaling and terminal errors.
* The [independent comparison implementation](../negative-independent/README.md)
  supplies the GMP node calculator, continuum defect charges, field
  ranges and directed binary64 sweeps. Its former moving-section
  arithmetic is excluded. The new driver also applies the comparison
  to the positive cut, with its actual sign and packet data.

The mathematical derivations of regularity, continuum comparison and
cancellation are in the [transfer supplement](../../paper/stage4_transfer/).
The [new supplement](proof.md) specifies the joins, including how the
comparison columns, physical coordinates and true clock are used.

The RT existence and weighted correction theorem, parity and gauge,
geometric identities, regularity and continuation, the growing
eigenpair and spectral bounds listed in the proof remain upstream.
Downstream transport after the signed launch, trapping, dispersion,
exterior estimates and Cauchy identification are outside this result.
No conclusion about general library correctness or the full theorem
follows from reproducing these numbers.

## Reproduce

From the repository root, install the RT dyadics and raw proposal tree
under their repository paths as in the
[release guide](../../output/pdf/four_stage_illustrated/ILLUSTRATED.md).
The required proposals are **tmp/stage4-shape/lin**, the **0** subtrees
at the 17 cut nodes under **tmp/stage4-late**, and the corresponding
cut files including positive local fits. The
[template manifest](templates/pins.json) identifies the terminal files.
The initial profiles and proposed periodic face are under
**plan/centre_cone/results**. The previous review programs linked above
must be present.

Use a little-endian POSIX system with fork, Python 3.12, NumPy, clang++
with C++20, signed 128-bit integers and overflow sanitizers, and GMP
with C++ bindings. Pass **--gmp PREFIX** if the headers and libraries
are outside the search paths. The job count controls worker pools.
The independent flow and chart computations can run concurrently.

~~~sh
set -e
p=.venv/bin/python
d=review/turn-reconstruction
w=$(mktemp -d)
"$p" -E -B -S "$d/rebuild.py" --out "$w/turn" --jobs 16 --compare
"$p" -E -B -S "$d/test_interfaces.py" --out "$w/turn"
"$p" -E -B "$d/test_turn.py" -v
"$p" -E -B -S "$d/window/test_bracket.py" -v
"$p" -E -B -S "$d/boundary/test_boundary.py" -v
"$p" -E -B -S "$d/templates/test_templates.py" -v
"$p" -E -B -S "$d/templates/endpoints.py" --out "$w/turn/templates"
~~~

The output directory must be new. The comparison switch opens pinned
outputs only after the fresh certificate has been produced. The
certificates contain hashes of the much larger regenerated objects.
They allow reproducibility checks and are insufficient by themselves
to verify the computations. A changed toolchain can change a valid
directed enclosure. Investigate any differing hash.

The 34 unit tests include signed arithmetic, exact recentering and primitives,
closed seams, invalid transfer guards, exchanged terminal signs, missing
image padding and rejection of an insufficient group allowance. The
[interface controls](test_interfaces.py) rejected 14 mutations of fresh
evidence, including a broken predecessor link with the file hash updated
to match, an incorrect tangent scale and zero inclusion slack. The
endpoint check evaluates 46 signed inclusions against the raw proposals.
An intentional invalid radix test prints an error before its rejection
is accepted. Further mesh checks are described in the three component
proofs. The code and analytical arguments have not been formally verified.
