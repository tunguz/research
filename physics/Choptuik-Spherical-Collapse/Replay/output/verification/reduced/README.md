# A reduced computer-assisted proof for the spherical family

**16 December 2026. Conditional, unrefereed.**
[Cross-stage audit and limitations](audit_whole.md) ·
[Spacelike family and explicit interval](spacelike_window.md) · [Window checker](spacelike_window.py) ·
[Window record](spacelike_window.json) ·
[Two-sided threshold](threshold_proof.md) · [Combined checks](threshold_proof.json) ·
[Positive mass proof](mass_proof.md) · [Original report](report.json) · [Reproduction](replay.md)

The [newest result](spacelike_window.md) covers the closed interval
\(-3.39\cdot10^{-90}\le p\le3.11\cdot10^{-90}\) for one smooth family of complete asymptotically
flat spacelike data. The [spacelike construction](spacelike_proof.md)
preserves the whole prescribed cone. The [early evolution](window_core.md),
[signed transfer](window_exterior.md) and [exterior argument](window_mass.md)
extend the threshold and both mass comparisons to this interval.
For \(0<p\le3.11\cdot10^{-90}\) the resulting bounds are
\(.0219\,p^\gamma<M_f/R_0<559000\,p^\gamma\).
This quantitative version uses the inner spectral contour.

The [two-sided verification](threshold_proof.py) concerns one fixed
compact family of complete outgoing data for sufficiently small \(|p|\).
On the negative side the [signed transfer](negative_family.md),
[112 weak cuts](negative_core.md) and [exterior comparison](negative_exterior.md)
give causal completeness and Bondi mass tending to zero. The
[critical argument](causal_proof.md) shows unbounded central curvature
in finite proper time, with all earlier cones escaping in finite total
Bondi time. The positive side forms a black hole. The parameter
neighborhood in that earlier argument alone is existential.

The [Stage 4 verification](mass_proof.py) gives
\(.0219\,p^\gamma<M_f/R_0<652000\,p^\gamma\) on the fixed compact
family for sufficiently small positive \(p\). It follows the selected
incoming ray through a physical restart, retains the squared radius
at strict trapping on each leaf and starts the exterior estimate four
returns before departure. The original [runner](verify.py) and report
remain reproducible with the wider constants.

The [RT existence proof](rt_proof.md) constructs fresh inverse
candidates from the reference tables. Its [result](rt_proof.json)
bounds the joint weighted correction by \(2^{-279}\), improving on
the \(2^{-277}\) allowance retained in the later calculations.
The [independent numerical verification](kernels.md) checks the finite
evolution and count, every signed Jacobian and the propagation
inequalities, then repeats the final crossing in two arithmetic models.
The [inventory checker](kernels.py) joins those results to this proof.
The [independent source and phase proof](source_proof.md) reconstructs
the spatial, strip, high-input, trial and clock bounds from the RT
reference and signed proposals. Its [separate result](source_proof.json)
lowers the complementary radius bound to 48.15 and the inner contour
feedback to .487375. The original report below keeps its wider constants.

The [independent continuum proof](continuum_proof.md) gives the
regularity and operator lemmas, the [gauge and section identities](section_proof.md)
and a separate [first-turn proof](continuum_return.md) for a \(C^1\)
ball of radius \(10^{-10}\). Its [combined record](continuum_proof.json)
checks the numerical premises of the local graph argument.

There are two conclusions. The local result concerns the dimension of
the set of data that stay near the RT echo. The global result concerns
the outcomes on this transverse family. Each uses the same growing
mode. Both signed trajectories can be analyzed without the local graph.
The graph result identifies the crossing with the local retention set.

## Statements and proof dependencies

| Stage | Claim under the indicated hypotheses | What was checked in this run |
|---|---|---|
| 1. Background | The RT solution supplies a regular signed echo with physical log-radius half-period \(T\). | RT reference and error data, Hypothesis B background comparison, simple turn windows and a Track 2 axis estimate. The separate [RT reconstruction](rt_proof.md) supplies existence and the error bound. |
| 2. Instability | A positive simple \(\mu\) dominates the fixed-clock return. For the local result one physical expanding line remains after removing the two gauges. | [Forward proof](dominant.md) and [inner circle](local.md). Rebuilt 128 propagator blocks, source and high-energy bounds, the finite count and the radius-.9 comparison. |
| 3. Local threshold | On physical \(C^2\) section data the proposed local set is a codimension-one \(C^1\) graph. | First-return enclosures at both regularities and strict rate separation. The [moving-label graph](continuum_proof.md#4-linear-evolution-gauges-and-the-core-graph) and [physical transfer](section_proof.md) use different regularity levels. |
| 4. Positive mass law | For the specified compact family there is strict formation and the final-mass log slope tends to \(T/\log\mu\) as \(p\downarrow0\). | [Family](family_proof.md), [signed wave](wave_proof.md), [trapping](trapping_proof.md) and [exterior](exterior_proof.md), with the [same-member comparison](mass_proof.md). |
| 4. Two-sided threshold | \(p=0\) is the unique local boundary in the family between dispersion and black-hole formation. | [Negative residuals](negative_cut.md), [launch](negative_family.md), [core](negative_core.md), [dispersion](negative_exterior.md), [critical solution and completeness](causal_proof.md), and the [joint comparison](threshold_proof.md). |
| 4. Spacelike data and parameter interval | Both endpoints of the extended interval above, including the positive mass comparison. | [Initial cone](window_taper.md), [large-radius contraction](spacelike_end.md), [Cauchy identification](spacelike_proof.md) and [quantitative proof](spacelike_window.md). |

The first calculation uses an energy ellipse for the high input and a
single trial vector. On its complementary invariant subspace the spectral
radius is below 62. This suffices for relative decay against \(\mu>100\).
It does **not** imply decay in absolute norm. The local branch and
the [explicit interval](window_core.md) both use the inner contour.
The latter needs a quantitative resolvent bound for the initial linear
mismatch. The qualitative mass law only needs relative decay. The original
inner homotopy cost is below .824. No radius-21 count, folded central pencil, or Theorem 4′
eigenvector bracket is used to infer these bounds. Some legacy producers
authenticate extra historical files. Those reads and the mathematical
inputs of the reduced implications are distinguished in [the replay notes](replay.md).

## Conditional positive-family theorem

Use the [compact taper and affine direction](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone)
with \(c=10^{-50}\), initial radius \(R_0\), and the signed choice
\(p>0\). In the coordinates of [entry](entry.md), put
\(t_j=\eta p\mu^j\), where \(\eta>0\) is the launching overlap.
Let \(u_*=.0003322\). For all sufficiently small \(p\) choose \(n\)
with \(u_*/\mu\le t_{n-1}\le u_*\). The intervals meet exactly.
Let \(b_n=t_n\), \(R_n=R_0e^{-nT}\). Then
\[
   u_*\le b_n\le\mu u_*,\qquad
   R_n/R_0=(\eta p/b_n)^\gamma,\qquad \gamma=T/\log\mu .
\]
These are linear reference labels and an exact radius clock. The
nonlinear trajectory need not be a linear eigenmode.

The [small-trajectory argument](continuum_proof.md#5-separate-implication-for-the-positive-trajectory)
and [independent family calculation](family_proof.md) cover both
predecessor depths for one physical trajectory. The launch error,
including a \(10^{-14}\) reserve in ordinary wave norm, uses at most
.900294 of each signed transport allowance. The [wave comparison](wave_proof.md)
verifies all 6,727 post-cut changes of polynomial on the 47 closed
groups. It checks regularity and continuation through 145,464 accepted
time steps. At \(p=0\) the family has the exact RT interior up to
scalar shift.

The [annular proof](trapping_proof.md) bounds the radius at the
preceding marginal sphere by retaining the radius at strict trapping
on the same incoming ray. It gives \(r_A>.002816473R_n\).
The [exterior proof](exterior_proof.md) starts at \(i=n-4\).
It bounds the absolute first harmonic over 14 half-periods and gives
\(Y_1<.011176<.014\), where \(Y_1\) is the exterior bootstrap
quantity. Its fixed-member limiting argument gives
\[
 .0014082365 R_n < M_f < 33.16 R_i < 32606 R_n .
\]
For the lower coefficient the [combined checker](mass_proof.py)
keeps the restart scale, stopping area and amplitude on the same
closed leaf before minimizing over all 863 leaves. The result is
\[
 \boxed{\quad .0219\,p^\gamma < M_f(p)/R_0 < 652000\,p^\gamma,\qquad
 .37396071601257403408 < \gamma < .37396071601257412325 .\quad}
\]
In particular the difference
\(\log(M_f/R_0)-\gamma\log p\) stays bounded. Dividing by
\(\log p\to-\infty\) proves the exponent limit. The large constants
are sufficient for this asymptotic conclusion. The additional
[explicit estimate](window_mass.md) supplies an onset and a smaller
upper coefficient. These bounds give no claim of a constant prefactor.

## A failed shortcut

At the quarter phase the [optical constraint check](terminal.md#3-the-quarter-phase-entropy-is-nonpositive-on-the-whole-cone)
gives \(Y(B)=-4\mathcal U(g_B)\le0\) for **every** truncation of
the archived restart. A moving radius cannot rescue the proposed
positive entropy test there. The calculation uses no null crossing
data. The successful trapping argument uses 863 closed cells on the
same 47 groups, retaining affine restart times and signed transport.
It does not establish a group-free analytic criterion.

## Independent reconstructions and continuum transfer

The [operator argument](operator_transfer.md) derives the outgoing
trace estimate, the true-phase column estimates and the dual
functional. Its local branch constructs a graph in moving labels,
transfers it to the physical section using the actual launch direction
and treats the collar by contraction. Its positive-family branch instead
uses the variation equation in the uniform norm and a separate derivative
bound along smooth trajectories. The [continuum reconstruction](continuum_proof.md)
checks the equations and their matching to the numerical inputs.
The [new contour comparison](continuum_spectral.md) can use just
two half-period bounds for the high-mode response, with feedback
below .908. The full grid improves this to .742. Both routes avoid
the separate logarithmic-norm estimate. The signed energy calculation
gives an additional check below .488.

The [small-return calculation](shape_residual.md) reproduces 2,064
integer ceilings and bounds 1,290 higher-order costs from the five
raw proposals on each of 129 slabs. A second proof places the true
zero-amplitude center inside 7,397,376 field boxes. Both signed
consumers used exactly these boxes. This removes the need for a
separate five-node trajectory theorem to justify those two Jacobians.

For the subsequent finite returns the [graph reconstruction](graph_residual.md)
bounds each degree through nine in the wave and the clock, the two
analytic tails and the three physical gains. This calculation concerns
the polynomial template for the one positive trajectory. It has no
dependence on the local invariant graph of Stage 3.

The [positive ray calculation](ray_residual.md) treats the integrated
constraint residuals, both evolution equations and both seam jumps
on 6,856 full boxes. It includes affine speeds, splits, a separate
refined launch and the divided scalar costs used on the first three
slabs. The [signed transfer](signed_transfer.md) explains how these
inequalities reach the same member's physical restart and null ray.
A second lower bound \(R_b/R_n>.0110799503\) on all 863 leaves uses
radial integrals and Bernstein coefficients. The original mass calculation
uses the weaker floor .01. The new one uses the actual leaf enclosures. The cut constant includes the
largest of the three subgroup changes in both replay variants.

The [exterior transfer](exterior_transfer.md) gives the continuation,
projection and virial steps and a direct fixed-member limit proof.
Compact initial data give an integrable spatial majorant of the energy
density. A time average then identifies the limiting cylinder and
Bondi masses, without assuming pointwise late-time decay.

## Scope and remaining assumptions

* The [RT reconstruction](rt_proof.md), [continuum and graph proof](continuum_proof.md)
  and [section argument](section_proof.md) require mathematical review,
  as do the analytic steps in the [positive mass proof](mass_proof.md)
  and [signed threshold proof](threshold_proof.md).
  The checks assume the stated Arb, IEEE 754 and compiler semantics.
* The [independent finite calculation](spectral_kernel.md) receives the
  [source, trial and phase estimates](source_proof.md) as inputs. Their
  RT inputs are checked separately by the [background proof](rt_proof.md).
  The [signed comparison](kernels.md) is joined to the
  [finite-amplitude continuation proof](wave_proof.md). The [machine probes](machine_kernel.md)
  tested one host and compiler. They do not establish the arithmetic
  model for all inputs or other platforms.
* The [explicit interval](spacelike_window.md) concerns the specified
  exterior and one spacelike family. The global Cauchy identification
  uses an external smooth Einstein–scalar theorem. Other exteriors,
  a quantitative chart radius for Stage 3, and a periodic leading
  coefficient and its derivatives are outside this implementation.

For the status of older arguments and their corrections use the
[four-stage audit](../audit/README.md).
