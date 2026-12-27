# Independent audit of the reduced four-stage proof

**16 December 2026 · Working tree based on `ac8bfd0` · Spherical Einstein–massless-scalar system**

[Background audit](audit_rt.md) · [Spectrum and local graph](audit_spectrum.md) ·
[Nonlinear transfer](audit_nonlinear.md) · [Cross-stage checker](audit_whole.py) ·
[Full positive product rebuild](audit_positive.md) ·
[Independent phase transfer](audit_transfer.md) ·
[Integer products for both signs](audit_integer.md) ·
[Evidence inventory](audit_whole.json) · [Replay guide](replay.md)

## Verdict and scope

I found no counterexample to the [reduced theorem](spacelike_window.md)
in the steps reviewed. The conclusion remains **conditional**. There
were omissions in the recorded connections between numerical proofs,
a dependency error in the overview and an incorrect weight loss in
an older alternative argument. The additional checks and corrections
below address these issues for the present inputs. The largest remaining
risks are the unformalized continuum arguments, the arithmetic of the
large interval kernels, and the ability of a separate reader to reproduce
the calculation from the available inputs.

The object audited is the current four-stage argument in this directory.
Its global statement concerns **one specified smooth spherical family**
on the closed parameter interval
\([-3.39\,10^{-90},3.11\,10^{-90}]\). The sign of \(p\) selects future
dispersion, the critical member or black-hole formation. For \(p>0\)
the comparison is
\[
 .0219\,p^\gamma < M_f/R_0 <559000\,p^\gamma,\qquad
 .37396071601257403408<\gamma<.37396071601257412325 .
\]
Here \(M_f\) is the limiting Bondi mass. A bounded logarithmic remainder
gives the exponent limit. It leaves open convergence or oscillation of
the prefactor. The audit gives no extension to general families,
nonspherical data, a unique global critical solution, or an event-horizon
area law. The [older audit](../audit/README.md) includes separate
manuscript, central-count, fine-structure and late-accretion claims.
Success on this route cannot validate those stronger branches.

## Findings ordered by consequence

| Consequence | What the audit found | Disposition |
|---|---|---|
| Reproduction from a checkout | At the time of the audit `git ls-files output/verification/reduced` was empty. Local reports, new checkers and tests were present. Raw proposals and some intermediate streams also live in ignored scratch directories. | The result applies to this working tree. The [inventory](audit_whole.json) records hashes for the reduced sources, linked JSON and all eleven local compressed ledgers. Publication still needs the complete source and input package or a tested regeneration recipe from a clean checkout. |
| Composition of the early comparison | Equal maxima in the dual trajectory leave spatial values undetermined. The force digest omits jump and displacement prices. The scaled cut digest omits separate launch quantities. | [Direct checks at use](audit_nonlinear.md) verified the 258 accepted tubes, 129 forced shape updates and the scaled launch with its divided prices. Include these checks in a replay. The shorter summaries alone do not close these joins. |
| Inner spectral estimate | The overview previously assigned this only to the local graph. The explicit window also uses the true-phase forced resolvent to bound a linear mismatch divided by amplitude squared. | Corrected [overview](README.md), [local note](local.md) and [kernel note](kernels.md). A relative gap suffices for the qualitative small-family argument. The numerical window requires additional decay. Neither global argument uses the nonlinear retention graph to prove the signs. |
| Historical block inverse | The alternative RT calculation charged a degree loss of 140 on an inverse supported on \(250\times750\). | Corrected [§5](rt_contraction.md#5-alternative-using-the-original-rt-blocks) to \(249+749=998\). The code already charged 998. The primary proof uses a different inverse. |
| Boundary of a numerical claim | The graph clock and the RT clock look identical at binary64 precision. Containment has clearance only about \(2.10\,10^{-38}\). | [Exact decimal endpoint comparison](audit_nonlinear.md) passed. Midpoint agreement or interval overlap alone would be insufficient for this use. |
| Scope of inspection commands | Reading the terminal success record or using the window replay leaves earlier certificates as inputs. The source checker additionally reads older positive-family records. | The read probe and full record graph below separate operational dependencies from logical ones. A component rebuild and equality with the archived report are separate tests. |

## Logical order and possible cycles

**1. RT background.** The [existence proof](rt_proof.md) can be checked
before the spectrum. Construct the two inverse proposals, bound the
finite and tail defects, apply the joint contraction and eliminate the
constraint at an interior weight. Differentiated constraints need that
loss of weight. Treating them as bounded at the endpoint would require
a separate proof. The [second calculation](audit_rt.md) bounds the
image ratio by .626 at \(2^{-279}\), the Lipschitz constant by .039
on the larger ball and the sharp defect by .944 on an interval of
interior scales. The looser \(2^{-277}\) later allowance is therefore
consistent. The signed echo uses \(T\) for a half-period and \(2T\)
for the full scalar period. Neither the optional downstream handoff
nor a uniqueness theorem for other RT solutions enters this inference.

**2. Linear return.** The exact signed return, the projected finite
return and the physical section are distinct. Establish the launch
errors of the prescribed trial from the RT enclosure before interpreting
the first variation. Use the first variation alone for the residual
of the line. Only after isolating that line can the matched variation
be interpreted as an estimate on the actual growing direction. This
order avoids assuming the eigenvector in its own verification.

The [alternate determinant argument](audit_spectrum.md) encloses all
coefficients by evaluating the degree-81 polynomial at 82 roots of
unity. A comparison error below 9.536880 against a boundary modulus
of at least 14 gives 78 inside and three outside radius .9 in the finite
problem. A finite root count alone cannot establish the continuum
conclusion. The high-mode energy inequality, integrated exit trace,
low-to-high discrepancy, homotopy and binary-to-true phase transfer
are essential. The [independent forced estimate](audit_spectrum.md)
uses two half-period maxima, still requiring coverage of all high
cells. It gives a resolvent bound below \(2\,10^9\). One physical
expanding direction remains after the time and generator gauge
directions \(1,\rho^{-1}\) are accounted for. The complementary
radius bound 48.15 from the forward argument alone permits growth.

**3. Local retention.** The [operator proof](continuum_proof.md) and
[physical transfer](section_proof.md) require compatible graphs on the
two regularity levels. At a moving foot, differentiating composition
costs a spatial derivative. The proof uses moving labels and the
\(C^2\)-to-\(C^1\) physical transfer for the scalar graph equation.
The reverse implication needs the persistent collar and backward
choice of generator to stay in a tube around the *whole* phase orbit.
Proximity to the initial phase at every iteration would be an extra
assumption. The [independent first-turn calculation](audit_spectrum.md)
checks the event at radius \(10^{-10}\) in the specified core norm.
It supplies no numerical basin for infinite retention. Transversality
is local to the physical section. The global signs on the explicit
interval do not follow from the implicit function theorem.

**4. Family and global outcomes.** The direction and collar are fixed
before the sign split. For \(t_j=\eta p\mu^j\), the common normalization
gives \(|\eta-1|<2.32\,10^{-15}\). The launches, cut errors and phase
ranges must refer to the same signed return and same incoming ray.
At \(p=0\) use the direct critical geometry, without dividing by
\(p\) or assigning a departure index. The [critical argument](causal_proof.md)
uses the shrinking radius and nonzero repeating curvature sample for
blowup, and the edge lapse estimate for the separate finite Bondi-time
claim. Critical curvature blowup by itself gives no statement about
cosmic censorship or continuation through the vertex.

* For the negative branch the weak cut needs both the interior bound
  and the outward comparison on its actual earlier trace. Small interior
  data alone would allow arbitrary incoming radiation from outside.
  The [history and decay proof](negative_exterior.md) uses the same
  516 earlier strips and all 126 post-launch streams. The negative
  geodesic proof needs an integrable bound on the metric time
  derivatives in addition to decay of mass. Integrating the logarithmic
  energy bound along nondecreasing retarded time controls all velocities,
  with the regular Cartesian chart at the axis.
* For the positive branch the [strict crossing](trapping_proof.md)
  has to occur on the selected incoming ray. Until its first zero,
  radial mass monotonicity and nonincrease along that ray transfer its
  mass to every escaping cut. If expansion has already vanished farther
  out, the escaping interval ends earlier. Continuation on each finite
  label rectangle up to that endpoint avoids assuming an untrapped
  coordinate system through the horizon. The [wedge estimate](exterior_transfer.md#3-the-moving-region-and-the-virial-estimate)
  needs the positive mass floor. The [moving-boundary projection](exterior_transfer.md#4-why-the-projection-controls-the-response)
  uses \(X'\ge0\) for the sign and \(X'<1\) for connected intersections.
  Finally fix the member **before** taking the time average. The compact
  initial tail, bounded inverse lapse ratio and finite initial mass give
  an integrable majorant \(C_p(1+\log x)^2/x^2\) for \(x\ge1\).
  The virial bounds at fixed radii force the averaged exterior mass to
  vanish. Both the cylinder mass and Bondi mass have limits, which then
  agree. No uniform convergence in \(p\) is required.
* The [spacelike realization](spacelike_proof.md) has two logically
  separate inclusions. Gluing a past development across the complete
  slice embeds the constructed future by maximality. Conversely the
  rotation-invariant product coordinates in the maximal development
  order radial null curves by the flow label, even where areal radius
  stops increasing. Tracing back to the initial slice or regular axis
  recovers the compact characteristic past triangle. This exhaustion
  is needed to identify escape in the entire future. The smooth Cauchy
  theorem is external. The application uses zero potential,
  \(\phi=2\psi\) and the reversed extrinsic curvature convention in
  [Ringström, §§2 and 10](https://people.kth.se/~hansr/mghd.pdf).
  The collar time and past cutoff are common existential choices.
  The ADM excess concerns radiation before the prescribed cone and
  must not be added to \(M_f\).

## Independent quantitative checks

[Cross-stage arithmetic](audit_whole.py) uses the Python standard library
without importing the checkers. Inputs are interpreted as exact rationals
from strings or exact values of decoded binary64 numbers. For positive
square roots the bounds are consecutive grid points from integer square
root. For \(1\le y\le2\), write \(x=(y-1)/(y+1)\). After 44 terms of
\(2\sum_{j\ge0}x^{2j+1}/(2j+1)\), the tail is at most
\(9/(4\cdot89\cdot3^{89})\). Dyadic reduction handles larger logarithms.
For exponentials reduce the absolute argument by 64, bound the remainder
after degree 36 by \(2/37!\), square six times and invert for negative
arguments. The Horner recurrences have nonnegative factors. Each directed
floor or ceiling uses grid spacing \(10^{-40}\). These enclosures prove
the displayed exponent interval from the RT duration and multiplier
uncertainty independently of the original logarithm implementation.

**Departure and reset.** Choose the least \(n\) with
\(|t_n|\ge U_\pm\). The exact checks give the following downward
bounds on \(U_\pm-(1+e)|p_{\rm end}|\mu_{\rm hi}^{43}\), where
\(e=2.32\,10^{-15}\). The lower projection at echo 44 exceeds each
cutoff at its corresponding endpoint. Hence \(n=44\) at the endpoints,
and \(n\ge44\) for every nonzero parameter between them by monotonicity.
The origin has no such index.

| Side | Cutoff | Slack at echo 43 | Covered \(\lvert t_{n-1}\rvert/.0000151\) | Groups |
|---|---:|---:|---:|---:|
| Negative | .0003624 | \(2.93011841\,10^{-7}\) | \([15/64,24]\) | 14 |
| Positive | .0003322 | \(1.553636\,10^{-9}\) | \([7/32,22]\) | 47 |

Sorted endpoints prove that each interval is covered and contains
\([U_\pm/\mu_{\rm hi},U_\pm]/.0000151\). Moving the endpoints to
\(-3.40\,10^{-90}\) or \(3.12\,10^{-90}\) defeats the echo-43 test.
This diagnoses the limitation of the proof, without inferring a
physical change of outcome there.

From the [core recurrence](window_core.md), start at \(b_0=.192\)
and iterate \(b_{j+1}=.15b_j+2\,10^9+10^{26}(.0288)^j\) to \(j=23\).
At this point \(b_{23}\) is a supersolution for every subsequent step.
The remaining linear term decreases, so the error at \(n-21\) is
below \(48\,416\,313\,798\). Restart with the relaxed \(1.3\,10^{11}\)
and compute the reset envelope exactly, comparing every step to the
stored outward bounds. Both signs give an error below .014851 at
\(n-5\), strictly inside the .015 allowance. These scalar checks assume
the analytic estimates producing the recurrence.

**Trapping and units.** On every clock group the rational subintervals
\([j/d,(j+1)/d]\) partition \([0,1]\) including endpoints. Check strict
signs in both null backends. Take the upper launch coordinate \(x_+\),
the larger endpoint of the affine speed \(\beta_+\), and the number
\(N\) of coarse rows directly from the clock packet. A lower price
for the mass coefficient on that leaf is
\[
 \frac12 e^{-(.48+N\beta_+/500)} E_-\sqrt{S_{\rm stop,-}}
 \left(\frac{1-e}{\mu_{\rm hi}\,.0000151\,x_+}\right)^{\gamma_{\rm lo}} .
\]
The base exceeds one on every leaf. The radius lower bound exceeds
.002816473 in departure units. The floors of **all 863 prices** at
scale \(10^{12}\) match the archived digest. The minimum floor is
21,917,187,690 on \((g,j,d)=(6,8,32)\). This checks the conversion
including the factor of two. The actual crossing still relies on the
transport, restart and null estimates.

**Revised exterior.** At \(x_0=6\,10^{-6}\), the ratio between the
twelve-period growth bound and the required growth to reach \(x=1\)
is at least 1.1331. Here the normalized generator satisfies
\(x'=1-a\), \(k\le k_b\), and \(d\log(e^x-1)/ds\ge1-k_b\).
Use the RT integral with the actual edge error, without imposing
periodicity on the perturbed metric. There is a shorter check of the
remaining travel. Integrate
\[
 \int_1^{\log(CV)}\frac{dx}{1-1.23e^{-3x/4}}
 =\frac43\log\frac{(CV)^{3/4}-1.23}{e^{3/4}-1.23}.
\]
For \(C=3000,\ V=2\,10^{17}\), the stronger sufficient condition
\[
 (CV)^3 < [(e^{3/4}-1.23)e^{(3/4)28T}]^4
\]
holds. The sum fits into \((44-4)T\). The far-field contribution
to \(\sqrt{x}|q|\) is below .002448441 with power .54.

For the response, substitute \(P\le C_I I+C_W W\) in the quadratic
inequality **first**, using letters for the norms in
[the projection argument](exterior_transfer.md#4-why-the-projection-controls-the-response).
With \(u=(1-2C_W)^{-1}\), the resulting coefficients are
\[
 a=2(R_1+R_2 C_W)u^2,\quad
 c=2C_I(2a+R_2u),\quad d=4C_I^2(a+R_2u).
\]
The loss after maximizing over the boundary norm is
\(d+c^2/[4(1-a)]\). Recompute the incident and tail integrals using
Machin's identity and alternating rational bounds for \(\pi\).
Rounding each of the cost, early and late terms up to \(10^{-8}\)
before combining gives
\[
 Y_1\le .009561199<.011,\qquad
 1500(1-e^{-2Y_1})
 \exp[4T+\gamma_{\rm hi}\log((1+e)/.0003322)] <558509.
\]
The check uses the same exterior differential inequalities as the
original proof. It independently verifies their final numerical
implications, including the sign of the mass conversion.

**Raw polynomial challenge.** [The node audit](audit_nodes.py) takes
a chart with maximal recorded integer ceiling for each cut, prefix or
clock family. Ties use the earliest chart. It checks the endpoints
and midpoint there. This gives 153 positive and 45 negative node
evaluations across 66 groups of input charts, distinct from the 61
groups of final launches. Instead of rounding products to a fixed
scale, write each time row as \(P(z)/(D z^s)\) with integer coefficients
and \(y=(z+1)^2/(4z)\). The numerator of its radial derivative is
\[
 4(z^2P'-szP)/(z^2-1).
\]
Demand an exact zero remainder. Differentiate the complete \(k^2n\)
and \(k^2d\) products. Full integer convolutions and the sum of
absolute Laurent coefficients give seven exact masses per node.
All 1,386 comparisons passed. Positive comparisons are to the
**nine-node maxima** of that chart. Negative comparisons are to
the live rounded node evaluations. These are selected checks of
real input data. They neither establish all nodal bounds nor replace
the continuum interpolation, alias and jump calculations.

**Follow-up on every positive node.** The [full product audit](audit_positive.md)
rebuilds the first-pass bounds from raw integer proposals and checks them
with a second Laurent implementation. It covers all 61,704 occurrences
on 6,856 charts, including all shared nodes. The sample above remains a
separate test of calculations without intermediate grid reduction.

**Follow-up on the shared continuum routines.** The [transfer
audit](audit_transfer.md) takes both fresh sets of nodal prices through
all 6,856 positive charts using only the Python standard library.
It reconstructs the phase interpolation, nonlinear remainders, two
restart jumps, refined launch and three divided scalar rows.
All 61,704 ordinary comparisons per implementation are strict. A
separate comparison reproduced the same exact remainder and jump
values as the FLINT implementation.

**Follow-up on all active products without FLINT.** The [integer
proof](audit_integer.md) reconstructs 673,155 nodal upper bounds on
both signs using standalone GNU MP. It passes all 96,165 ordinary
continuum comparisons strictly, plus the separated and refined launch
checks. The direct run needs no earlier nodal prices. Its separate
comparison verifies both earlier positive inputs by dominance and
finds no increase in the published negative continuous charges.
A Python-only calculation challenges 469 bounds on 67 selected packets.
The comparison evolution and the other proof stages retain their own
arithmetic dependencies.

## What the programs actually depend on

There are three levels of evidence here.

1. **Record identity.** The [inventory](audit_whole.json) starts at the
   SHA-256 of `spacelike_window.json`. It follows exact digest values
   in the reports, using canonical JSON for the four RT components.
   There are 58 reachable reports. The remaining three standalone
   summaries are `local`, `signed_transfer` and `rt_contraction`.
   Parts of their arguments or code can still be used. The eleven
   compressed files are bound by the compressed bytes, decoded bytes
   or, for the graph rays, the five ordered proposal digests and
   concatenation. The source inventory snapshots the non-audit code
   and notes here. SHA-256 is used to compare data, without claiming
   to authenticate the origin of the first digest.
2. **Observed program reads.** [Fresh-process probes](audit_reads.py)
   observed 49 local JSON reports on the short window path, 42 on
   the upstream positive check and five on the standalone RT path.
   Eight files additional to the short window check appeared in the
   upstream check. They were `continuum_return`, `continuum_source`,
   `rt_exterior`, `rt_inverse`, `rt_residual`, `spatial_source`,
   `strip_source` and `trial_source`. The ninth linked report,
   `shape_residual_center`, is referenced by the older report. Its
   separate guarded reconstruction also matched. The probe counts
   Python open events in this directory. It misses native and
   subprocess reads and says nothing about whether a file is used
   to prove an inequality.
3. **Mathematical dependence.** The [source program](source_proof.py)
   compares against the earlier report, entry and exterior and carries
   the previous mass conversion as a regression check. Even the
   optional RT handoff requests the source inspection. This creates
   a backwards dependency when running those programs. In the proof
   order the trial and energy bounds are obtained before this comparison.
   Likewise `threshold_proof.same_family` checks the continuum graph
   metadata, although the signed comparisons themselves use only
   the linear direction and section identities. The graph assertion
   is needed for identifying the local retention set. I found no
   mathematical inference of the background from the mass law or
   of the global signs from the local manifold.

In particular, an unchanged window digest can coexist with an
unread, altered upstream file. The new audit traverses the entire
local inventory and compares the snapshot. The negative tests also
bypass authentication and perturb inputs *inside* the inequalities.
They exercise period doubling, seam gaps and overlaps, launch omissions,
invalid endpoints, undercharged reset and cylinder costs, non-strict
crossings, swapped traces and fields, and reordered terminal rays.

## Reconstruction coverage and residual risk

| Component | Work performed for this audit | Remaining reliance |
|---|---|---|
| RT | Rebuilt both inverse proposals and the joint proof, matched the handoff and phase, checked independent symbolic and rational identities | Original reference tables, support and analytic constraint arguments, FLINT and rounding model |
| Sources and finite return | Replayed the 1,024 radial knots, integer Fourier fit, high modes, strip, trial, phase and contour. Regenerated 128 blocks covering 2,048 panels and matched the full finite record. Rebuilt both dual records. | Authenticated proposals and samples, analytic passage to the infinite-dimensional operator |
| Local theory | Rebuilt the continuum comparison and first-turn rows. Repriced the event with a different matrix bound. | Function-space estimates, smooth dependence, graph compatibility, characteristic uniqueness and physical re-anchoring |
| Polynomial and arithmetic checks | Rebuilt 129 shape slabs, guarded center and optical graph residuals, all positive chart bounds, the machine probes and both complete null ledgers. The [integer audit](audit_integer.md) reconstructs all active signed nodal products and checks their extension to every phase without FLINT. | The exhaustive product run trusts GNU MP integer arithmetic and native execution. The Python-only product check covers selected packets. Machine probes do not prove compiler correctness. |
| Positive family | Replayed the 291 Jacobian streams on captured inputs and 288 range streams. Fresh transport matched the full report for four early paths, 47 prefixes and 240 suffixes. Rebuilt shape and forcing, early tubes, family, finite wave, trapping and exterior. The mass check charges 966,991,214 strict inclusions. | The Jacobian and field captures are linked to propagation by ordered hashes. The code paths share implementations. The continuum restart and first-contact arguments require review. |
| Negative family and threshold | Rebuilt the signed launch, negative cut and 33,300 nodal evaluations. Replayed all 117,920 accepted steps, constrained fields, boundary and weak cut. The full negative record matched, including the ledger hash. Recomputed the critical and dispersion comparisons. | Uniform smooth continuation at the axis and the causal arguments. The negative Bernstein endpoint check consumes transported tubes. |
| Spacelike interval | Replayed the taper and end, unit source on 1,032 strips, true-phase comparison, both reset grids and exterior integration. Matched the full window comparison. | External Cauchy theorem, geometric gluing and exhaustion, analytic inequalities for the infinite end |

The [arithmetic assumptions](machine_kernel.md) include exact integer
and rational operations, outward Arb enclosures, binary64 subnormal
semantics, rounding-mode control and the specified noncontracted native
operations. The probes on this host matched the stored report. Sticky
flags on signed calls and portability to a different compiler are
separate issues. A replay using the same source is useful for detecting
stale or mismatched results and cannot exclude a shared mathematical
or software error. The independent derivations above target selected
failure modes. There is no formal verification of the whole PDE proof.

## How to repeat the audit

Run from the repository root. The cross-stage checker only requires
the standard library and the saved inputs. The node, nonlinear and
rebuild checks also require the proposal trees, the two nodal ledgers
and the local numerical environment described in [replay.md](replay.md).
The [read probe](audit_reads.py) runs the inspected programs in fresh
processes. The default inventory check leaves its baseline unchanged.

~~~sh
p=output/verification/reduced
py=.venv/bin/python
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"$py" -B "$p/audit_whole.py"
"$py" -B "$p/audit_reads.py"
"$py" -B "$p/audit_rt.py"
"$py" -B "$p/audit_spectrum.py"
"$py" -B "$p/audit_nodes.py" --workers 10
"$py" -B "$p/audit_nonlinear.py"
"$py" -B -m pytest -q -p no:cacheprovider tests/test_reduced_audit*.py
~~~

The following sequence records the expensive checks. The
[rebuild wrapper](audit_rebuild.py) packages the separate scratch
runs for RT, panels, sources and negative interiors and compares full
JSON values. Use the reported scratch and memory requirements in the
component notes. The Jacobian check uses existing field captures. The
transport check regenerates the input and matrix sequences and the
cross-stage check compares every ordered digest. The independent
early joins additionally check the arrays omitted by those digests.

~~~sh
set -e
for target in rt sources panels machine dual shape-residual center graph shape charts jacobians ranges transport null negative
do
  "$py" -B "$p/audit_rebuild.py" "$target" --workers 5
done
"$py" -B "$p/continuum_proof.py" --rebuild --workers 5
"$py" -B "$p/mass_proof.py" --upstream --rebuild --workers 6
"$py" -B "$p/negative_cut.py" --workers 5
"$py" -B "$p/negative_family.py" --rebuild
"$py" -B "$p/threshold_proof.py" --replay
"$py" -B "$p/spacelike_window.py" --replay
"$py" -B "$p/audit_whole.py"
~~~

The original `charts` run verified the saved ledger digest, raw packet
identities, chart order, seams, interpolation, alias and launch charges.
The subsequent [full rebuild](audit_positive.md#reproduction) removes
the reliance on the old nodal ledger. Use its `build` command to run
both computations. The optional `nodes` target here runs only the
original product implementation. Use the [separate transfer replay](audit_transfer.md#reproduction)
on those fresh products for an independent extension to every phase.
The [integer replay](audit_integer.md#reproduction) produces and checks
new prices for both signs without the earlier nodal streams. Passing
the optional comparison arguments adds the cross-checks against them.

The broader test selection passed 614 tests during this audit. The
final 35 audit tests, including two later stream-swap tests, also
passed. The selections overlap. Run the broader selection in zsh
or bash with the additional cases now in the tree using

~~~sh
RT_RESIDUAL_LIVE=8 "$py" -B -m pytest -q -p no:cacheprovider \
  tests/test_reduced*.py tests/test_bondi_dilation*.py \
  tests/test_hypothesis_b_checks.py tests/test_hypothesis_lwp_checks.py \
  tests/test_bondi_stage4_{smooth_family,critical_dispersion,exterior_edges,exterior_bernstein,spacelike_family,negative*,*window*,family_transfer}.py
~~~
