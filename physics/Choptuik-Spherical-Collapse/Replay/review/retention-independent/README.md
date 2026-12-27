# Independent Stage 3 verification

**PASS_CONDITIONAL_STAGE_3_ENCLOSURES.** The [numerical certificate](certificate.json)
covers the physical turn, section and collar estimates used in
[Stage 3 of the four-stage paper](../../paper/four_stage_audit/local.tex).
The [graph proof](graph.md) derives local retention from the RT background
and the preceding spectral theorem. The proof of the graph is mathematical.
The [rebuild receipt](receipt.json) certifies a comparison of files.
Neither is a formal proof-assistant verification.

## What passed

* At the rising cut the background has two simple opposite turns per
  full scalar period. The gauge determinant exceeds 12027.68. The exterior
  coordinate has \(J>.54249\) for \(-10^{-12}\le x\le0\). For each
  \(0<d\le10^{-50}\) the launch and output margins in units of \(d\)
  are respectively below .667 and above 1.91945.
  See the [axis proof](axis.md) and [axis intervals](axis.json).
* With \(w_{\rm in}(0)=0\), every input in the closed \(C^1\) ball of
  radius \(4\cdot10^{-10}\) about the true rising wave on the core
  reaches a unique first falling turn. The solution continues through
  \(T+.08\), the inward speed exceeds .06324, and the absolute turn-time
  error is below \(3.88\cdot10^{-5}\). At \(10^{-10}\) that error is
  below \(9.66\cdot10^{-6}\), compared with the earlier
  \(5.80\cdot10^{-5}\) target. Here \(T\) is the physical log-radius
  half-period, approximately 1.72272620111391.
* For \(C^2\) data the box of Theorem 6 of the
  [first-return manuscript](../../paper/choptuik_first_return_and_codim1_stability.tex)
  closes at radius \(3\cdot10^{-10}\). The comparison also checks
  the numerical conclusions of Theorems 1 and 6 at their historical
  radii, including the longer time interval, cone bounds and endpoint
  signs. The scalar cone estimates use \(a=q_0/\rho\) and
  \(\epsilon_{\rm cone}=T/(2\pi\nu)-1\). The three factors
  \(q_0\sqrt\rho,q_0\rho,q_0\rho^2\) are below .40, .24 and .09.
  We do not certify historical intermediate ledgers, optimality claims
  or every differentiability statement of that manuscript.
* Given the independent Stage 2 count and growing-line bounds, the
  gauge multipliers are \(1,\rho^{-1}\) with \(2.87<\rho^{-1}<2.88\).
  For the exact gauge projection of the degree-192 trial,
  \(\lvert\eta-1\rvert<1.12\cdot10^{-15}\). The signed slope-normalized
  return on the physical section has a local codimension-one \(C^1\)
  retention graph transverse to this direction, with convergence in
  \(C^2([0,1+d])\) at rate \(O(.95^n)\).
  **The size of the retention neighborhood is existential.**
  All explicit input radii above concern one return on \([0,1]\).

## How the argument is divided

1. [Exact algebra](algebra.md) and [96 symbolic checks](algebra.json)
   give the variation of the normalized lapse, transport equations,
   integral kernel, derivatives, gauge and label identities.
2. [The first-turn proof](return.md) uses the zero of the initial
   perturbation at the axis, a direct integral of the squared symmetric
   kernel on one triangle, and a separate curvature equation. It needs
   no spectral estimate. The first four norms have no dependence on the
   fifth. The certificate field `C2_only` always requires the second
   derivative of the input error to be bounded by the same radius.
3. [The graph proof](graph.md) derives the loss-of-one-derivative
   launch, spectral transfer, contraction on nested exterior intervals,
   capture, compatibility, physical restarts and the converse with a
   common generator. One splitting at the rising turn suffices. The
   graph argument requires the background signs and margins, without
   needing a particular finite one-turn radius. It does not assume the
   graph estimate listed under H2 in the paper. The assignment of
   expanding directions uses the [Stage 2 proof](../spectral-independent/continuum.md)
   up to its count and growing-line estimates, before its gauge
   interpretation. No Stage 4 outcome is used.

## Independence and remaining assumptions

The analytic inputs are the regular RT echo with its parity and chart
identities, its weighted \(2^{-277}\) correction and continuation across
the cone, and the normalized Bondi evolution. The arguments for local
continuation, regularity and transfer are given in these notes and
require mathematical review. We did not reprove RT existence or
rebuild the Stage 2 contour here. The graph uses the
[independent Stage 2 certificate](../spectral-independent/certificate.json)
as a pinned premise. Its common phase, clock, period and gauge intervals,
exterior rank, feedback, multiplier, tangent and left-functional bounds
are checked at assembly. The growing-line orientation uses the same
[trial polynomial](../../plan/centre_cone/results/bondi_stage4_refined_mode.json).

The only upstream executable files staged by the driver are
[the independent dyadic parser and turn locator](../trial-independent/phase.py)
and [the independent ray fields and jets](../spectral-independent/high.py).
The reference table is [the RT dyadic file](../../output/verification/inputs/rt/RefAplusB.dat.xz).
The remaining numerical code is new here. No original Stage 3
implementation, archived return slab, phase/section ledger or Stage 4
kernel is supplied to the rebuild. The historical mathematical notes
provide target assertions and definitions. The two meshes share the
same new implementation. The second mesh checks sensitivity to grid
and precision. A separate Gauss–Legendre calculation checks all 225
log-Jacobian integral modes. Grid agreement by itself proves no bound.

Numerical trust includes Python, SymPy for formal algebra, python-flint
and Arb/Acb with their compiled dependencies for ball arithmetic, and
the usual compiler and hardware assumptions. The last propagation and
joins use only the Python standard library. This does not change the
published receipt or upgrade the entire project to unconditional status.

## Reproduce from the repository root

The recorded environment used CPython 3.12.16, python-flint 0.9.0,
FLINT 3.6.0 and SymPy 1.14.0. Parallel runs use POSIX fork. Set
`--workers 1` for serial execution.

~~~sh
.venv/bin/python -B review/retention-independent/rebuild.py --workers 16
.venv/bin/python -B -S review/retention-independent/propagate.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/retention-independent
~~~

The first command stages exactly the ten files listed in the
[receipt](receipt.json) in a new temporary tree. It regenerates the
axis and algebra, performs the independent modal check, regenerates
all primary and fine cells and runs both propagations. It compares
the five reports byte for byte, then checks the receipt. The temporary
tree is a file-list isolation test and uses the installed interpreter
and packages. The second command only replays the integer comparison,
hashes and joins against saved inputs. The third ran 39 tests,
including manufactured nonzero data, closed-form propagators and
invalid-input cases. A byte mismatch under different library versions
requires investigating the changed enclosures.

| Calculation | Phase × radial cells | Bits | Inward lower | Timing upper at \(10^{-10}\) |
|---|---:|---:|---:|---:|
| [Primary](certificate.json) | 2,048 × 1,024 | 144 | .06324 | \(9.66\cdot10^{-6}\) |
| [Refinement](refinement.json) | 2,560 × 1,152 | 176 | .06422 | \(8.65\cdot10^{-6}\) |

The [primary slab integers](coefficients.json) are included for fast
replay. The fine slab file is regenerated in the temporary tree and its
hash is recorded in the refinement report. Use `--write` on the
individual axis, algebra and propagation scripts only to regenerate
their respective records. The [cell generator](return_bounds.py) writes
the primary file by default. The rebuild driver's `--write` saves a
receipt only after all five comparisons succeed.
