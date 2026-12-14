# PC-3461 · Lean verification

**The existence proof is complete.** Lean proves the existence of non-affine regular vacuum data at \(\Lambda=-1\) on \([-1,1]\). The proof has no unproved premises. Lean and Nanoda also accepted the exported proof and its dependencies. See the [mathematical argument](../EXISTENCE.md), [final Lean theorems](Existence.lean.inc), [compilation log](results/existence.txt) and [export replay log](results/export.txt).

## Signed projection for negative Λ

[FullProjection.lean](FullProjection.lean),
[FullProjectionSection.lean](FullProjectionSection.lean) and
[FullProjectionBand.lean](FullProjectionBand.lean) prove conditional
results on uniqueness of the limiting shot and eventual regularity
on a compact band. [PeakEnclosure.lean](PeakEnclosure.lean) proves
the one-dimensional maximum and error bounds used in the finite
calculation, conditional on the curvature and Taylor estimates.
[EffectivePassage.lean](EffectivePassage.lean) and
[EffectivePassageODE.lean](EffectivePassageODE.lean) derive the
long-passage bound from the differential equations, nonnegativity,
a bound on the radial variable, the energy integral estimate
and a count of separated points.

The order-five proofs in [FiveEntropy.lean](FiveEntropy.lean),
[FiveProjection.lean](FiveProjection.lean), [FiveJacobi.lean](FiveJacobi.lean),
[FiveWide.lean](FiveWide.lean) and [FiveAnnulus.lean](FiveAnnulus.lean)
establish weighted entropy estimates, the numerical comparison and
exclusion of the outer annulus. Under the stated profile and chart
hypotheses, **Five.chartCapture** puts every candidate in the
inner disk of radius .012. The external interval matrices,
construction of the analytic chart and remaining geometric steps
are described in [the global proof](../FIVE_GLOBAL.md).

At order three [ThreeAnnulus.lean](ThreeAnnulus.lean) proves
the annulus exclusion, [ThreePeak.lean](ThreePeak.lean) deduces
global uniqueness from a local maximum, and [ThreeTopology.lean](ThreeTopology.lean)
proves upper-level path connectivity, attachment and the angular
range under stated assumptions. The [order-three proof](../THREE_GLOBAL.md)
supplies the analytic inputs outside Lean.

At order one [OneCap.lean](OneCap.lean) derives the mean and initial
confinement estimates from the matrix signs and scalar inequalities.
[OneCells.lean](OneCells.lean) and [OneCapCells.lean](OneCapCells.lean)
verify two subdivisions with 88 and 154 leaves using kernel reduction.
[OneBarrier.lean](OneBarrier.lean) gives the conditional variance
bound. [StripAttachment.lean](StripAttachment.lean) proves the
slope-based attachment deduction from a path and uniqueness, and
a polynomial comparison of angular levels.

At order zero [ZeroEntropy.lean](ZeroEntropy.lean) treats the
zero-angular-constant obstruction and centered integral bound.
[ZeroDisk.lean](ZeroDisk.lean) proves the conditional variance and
degree-46 radius estimates. [ZeroWide.lean](ZeroWide.lean) verifies
the mean and annulus deductions down to radius .116 for the larger
interval, assuming the entrance and analytic bounds. See the
[precise inputs](../LEAN_PROJECTION.md#9-order-zero).

[OverlapSlope.lean](OverlapSlope.lean) proves the high-order
curvature and rotation margins and the two-crossing theorem from
the [stated analytic and lift hypotheses](../LEAN_PROJECTION.md#10-high-order-slope-counts).

[AdjacentCaps.lean](AdjacentCaps.lean) verifies the
[seed and exponential inequalities](../LEAN_PROJECTION.md#11-overlap-of-consecutive-orders)
determining the first overlap of the reported intervals.

[UniformShot.lean](UniformShot.lean) proves the lifted crossing and
time estimates under the orbit hypotheses. [FixedAxis.lean](FixedAxis.lean)
proves strict ordering of greatest roots from the open alternatives.
See [the precise boundary](../LEAN_PROJECTION.md#12-shooting-and-fixed-axis-values).

[The five endpoint modules](../LEAN_PROJECTION.md#13-endpoint-integral-equations)
prove the contractions, holomorphy in the disk variable, the
degree-62 tail bound and inverse recovery. [MiddleStep](MiddleStep.lean) and
[MiddleContinue](MiddleContinue.lean) prove existence and error bounds
for one polynomial flow step, including stability under changes to
the initial point and amplitude.
[MiddlePolynomial](MiddlePolynomial.lean) constructs and verifies
the Taylor recurrence. [MiddleChain](MiddleChain.lean) joins
certified steps into one unique trajectory on a finite grid under
explicit numerical hypotheses. The numerical enclosures and joint
analytic dependence remain outside this replay.

The projection replay checks 252 declarations in 39 modules.
The [scope and hypotheses](../LEAN_PROJECTION.md)
explain the remaining analytic and geometric inputs. Run
`python3 lean/verify_projection.py` from the parent folder to reproduce
the [Lean and Nanoda checks](results/full_projection.txt).

## Main theorems

| Lean declaration in the PC3461 namespace | Conclusion |
|---|---|
| [analytic_existence](Existence.lean.inc) | The centered integral equations have a smooth bounded solution with both Dirichlet boundary conditions. |
| [non_affine_exists](Existence.lean.inc) | There are orbit data satisfying the original regularity and vacuum hypotheses with \(\Gamma'''(0)=\Gamma(0)/10000>0\) and no affine representation on the interval. |
| [not_affine_target](Existence.lean.inc) | The exact universal affine-rigidity proposition in the registered task is false. |
| [homogeneous_seed](Seed.lean.inc) | The constant profile \(\Gamma=3/14\) at \(\Lambda=-1\) also admits data with the required properties. |
| [reduced_affine_of_positive](Positive.lean.inc) | For \(\Lambda>0\), the reduced scalar equation, boundary conditions and regularity imply the affine conclusion. The next theorem proves the reduction from the original hypotheses. |
| [PositiveReduction.positive_affine](PositiveReduction.lean) | On any interval, positive Λ and the original regularity and vacuum hypotheses imply affine Γ. |
| [Positive.necessary](PositiveNecessity.lean) | Every positive-Λ solution on the normalized interval has the explicit profiles and matching Kerr parameters. |
| [Positive.classification](PositiveClassification.lean) | The parameter inequalities are equivalent to the existence of regular vacuum orbit data with the prescribed normalized warp and radial profile. |
| [Positive.unique_gram](PositiveReconstruction.lean) | The same oriented profile determines the entire angular matrix up to a constant shear and sign, including both endpoints. |

Lean checked that `AffineTarget` is definitionally equal to the type of the [original theorem](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/dae5be249ad02623ba54ac2201d97532e498ae38/tasks/PC-003461/environment/task/files/lean). The local proof uses the original definitions and omits the placeholder theorem. It proves `¬ AffineTarget`. No benchmark submission was made. The [full physics question](../FORMAL_SCOPE.md) also asks for classification up to isometry and compatible global identifications.

## Positive cosmological constant

The [positive-sign proof](../POSITIVE.md) covers both directions of the orbit classification. [PositiveReduction](PositiveReduction.lean) derives the scalar differential equation directly from the original matrix data. [PositiveProfiles](PositiveProfiles.lean) gives the allowed parameters, [PositiveTwist](PositiveTwist.lean) and [PositiveSpin](PositiveSpin.lean) determine the conserved angular constant, and [PositiveKerr](PositiveKerr.lean) verifies the Kerr parameter map and root structure. [PositiveFlow](PositiveFlow.lean) and [PositiveSingle](PositiveSingle.lean) handle the converse, including the zero-twist endpoint. [PositiveUnique](PositiveUnique.lean) proves uniqueness up to a real change of basis.

After setup, run `python3 -B lean/verify_positive.py` from PC-3461. The [runner](verify_positive.py) rebuilds the original comparison, compiles the 11 modules in a fresh private directory, checks 27 axiom reports and replays the exported declarations with their dependencies in Lean and Nanoda. See [the transcript](results/positive.txt) and [symbolic checks](results/positive-symbolic.txt). The [isometry and quotient proof](../POSITIVE_ISOMETRIES.md) uses geometric arguments outside the Lean modules.

## Negative cosmological constant

The [classification note](../NEGATIVE.md) gives the precise parameter set. In [NegativeClassification](NegativeClassification.lean), the namespace is `PC3461.Negative`.

| Declaration | Conclusion |
|---|---|
| [classification](NegativeClassification.lean) | Existence of the prescribed original orbit data is equivalent to the smooth scalar boundary problem with positive constants. |
| [parameters and normalized_iff](NegativeClassification.lean) | Every original solution produces an admissible normalized triple, and admissibility is equivalent to existence of a normalized original representative. |
| [range](NegativeClassification.lean) | Every admissible triple has \(0<g<1,\ p>0,\ 0<K<32/729\). |
| [unique](NegativeUniqueness.lean) and [unique_gram](NegativeClassification.lean) | Each triple fixes the interval, the profiles and the angular Gram matrix up to a constant shear and sign. |
| [opposite_iff and Opposite.symm](NegativeClassification.lean) | Choosing the other axis gives a well-defined involution. |
| [affine_iff and off_locus](NegativeClassification.lean) | The normalized warp is affine exactly when \(K=4gp(1-g)(p-g)\), and there are admissible triples violating this equality. |
| [non_affine](NegativeClassification.lean) | Regular non-affine data exist for each negative Λ. |

The [section estimates](NegativeSection.lean), [scaled flow](NegativeMatching.lean), [junction theorem](NegativeJunction.lean) and [finite subgroup classification](NegativeLens.lean) are further formal results. The definition of admissibility in Lean uses the smooth boundary problem. The local analytic and geometric constructions are checked separately below. For the global construction from the smooth two-axis data, see [the geometric classification](../GLOBAL_VERIFICATION.md).

After the setup below, run both commands from PC-3461. The second command needs SymPy 1.14.0 and does not need the gated files.

~~~sh
python3 -B lean/verify_negative.py
python3 -B verify_negative_symbolic.py
~~~

The [Lean runner](verify_negative.py) rebuilds the original comparison, then compiles 19 negative-sign modules and three shared modules in a fresh private directory. It checks 70 axiom reports and replays the exported declarations and dependencies with Lean and Nanoda. See the [formal transcript](results/negative.txt) and [independent calculations](results/negative-symbolic.txt).

## Global geometry for negative Λ

[Catalog.classification](CatalogResolution.lean) classifies actual [horizon inputs](CatalogInput.lean) up to horizon-pair, global spacetime and local spacetime isometry. [Original.five_iff](OriginalEquivalence.lean) relates the horizon equation to the five-dimensional Einstein equation. The [geometric proof guide](../GLOBAL_VERIFICATION.md) describes the assumptions, quotient maps, Kerr recognition and [lens counts](CatalogLabels.lean). [Catalog.family](CatalogFamily.lean) realizes the non-affine witness on every lens quotient at each negative Λ.

After the setup below, run `python3 -B lean/verify_global.py` from PC-3461. The [runner](verify_global.py) rebuilds the comparison and the global proof from source. [NegativeBranches](NegativeBranches.lean) imports the global classification, component theorems, fixed-level bifurcation results and quantitative order bounds. The [status report](../NEGATIVE_PROGRESS.md) distinguishes the Lean results from the further mathematical arguments and interval computations.

## Analytic endpoints and AdS isometries

[AdSResolution.axis](AdSResolution.lean) constructs the analytic germ and proves uniqueness among one-sided \(C^1\) profiles with the same data. [AdSResolution.shooting](AdSResolution.lean) provides the common interval, joint analytic dependence, inverse section map and velocity recovery. [AdSLocal.pair](AdSLocal.lean) proves the leaf and horizon-pair conclusion for regular normalized spacetime charts directly from metric isometry. [The verification note](../ADS_VERIFICATION.md) gives the exact scope.

```sh
python3 -B lean/verify_ads.py
python3 -B verify_ads_symbolic.py
```

The [runner](verify_ads.py) compiles 33 new modules and two shared dependencies after rebuilding the challenge comparison. It checks 97 axiom reports, replays the top module and exports the declarations with their dependencies for Lean and Nanoda. See the [formal transcript](results/ads.txt) and [independent checks](results/ads-symbolic.txt). [Branch topology](../BRANCH_TOPOLOGY.md) uses separate mathematical arguments and exact symbolic calculations.

## Lens-space quotients and isometries

The [verification note](../LENS_SPACES.md) treats both signs of Λ. The [main theorems](LensClassification.lean) compare the actual angular period groups for an isometry of the orbit fields. They use the original one-sided regularity equations at the axes.

| Lean modules | Results |
|---|---|
| [LensAxes](LensAxes.lean), [LensRods](LensRods.lean), [LensMaps](LensMaps.lean) | Uniqueness up to sign, transport of regular vectors and the signs forced by the first angular generator |
| [LensTorus](LensTorus.lean), [LensLattice](LensLattice.lean) | Free phase actions on the unit sphere in complex dimension two, discrete lattice enlargements, finite index and primitive periods |
| [LensLabels](LensLabels.lean), [LensSingle](LensSingle.lean) | Signed permutations, real reflection, and the single-rotation sign change on the sphere |
| [LensInterval](LensInterval.lean), [LensHomogeneous](LensHomogeneous.lean) | Extension of local profile comparisons and unitary conjugacy of the homogeneous actions |
| [LensBoost](LensBoost.lean) | Invariance of the leaf tangent space under metric and curvature preserving linear maps in the stated null frames |

After the setup below, run both commands from PC-3461. The second uses SymPy 1.14.0 and does not need the gated files.

~~~sh
python3 -B lean/verify_lens.py
python3 -B verify_lens_symbolic.py
~~~

The [formal runner](verify_lens.py) rebuilds the challenge comparison and compiles 11 lens-space modules plus [NonKerr](NonKerr.lean) and [NegativeLens](NegativeLens.lean). It checks 89 axiom reports, replays the top module, then exports every audited declaration with its dependencies to Lean and Nanoda. See the [transcript](results/lens.txt), [independent calculations](results/lens-symbolic.txt) and [scope of the geometric proof](../LENS_SPACES.md#4-verification-scope).

## Local comparison with Kerr

[NonKerr.lean](NonKerr.lean) imports the assembled proof. Its theorem `PC3461.NonKerr.obstructed_solution` retains a regular solution, the full first-order flow with zero energy, positive twist, positive third derivative throughout the interior and a diagnostic which is nonzero somewhere on every open subinterval. The module also proves that the diagnostic vanishes for affine profiles and checks the pointwise null-rotation calculation. See [the mathematical proof](../NON_KERR.md), [the replay of this module](results/nonkerr.txt) and [the global geometric verification](../GLOBAL_VERIFICATION.md) for the complete construction.

After the setup below, `python3 -B lean/verify_nonkerr.py` rebuilds the original proof, compiles the separate module with warnings treated as errors, checks five axiom reports and replays the additional results and their dependencies in Lean and Nanoda.

## Existence proof

[AnalyticExistence](Integral.lean.inc) asks for four real functions \(G,Q,w,T\) satisfying the [centered integral identities](Restore.lean.inc), positivity, the two zeros of \(Q\), smoothness of \(G,Q,w\) through the ends, \(|G-3/14|\le10^{-4}\) and \(1/2\le w\le3/2\). The construction below proves this proposition.

1. [Solve](Solve.lean.inc) gives the Dirichlet operator, comparison estimates and regularity of integral operators. [Smooth](Smooth.lean.inc) factors out the endpoint zeros and proves regularity of the quotient defining \(T\).
2. [Mean](Mean.lean.inc) and [Control](Control.lean.inc) handle the changes of weight in the two centered averages. [TBounds](TBounds.lean.inc) and [Beta](Beta.lean.inc) bound the integral terms and their differences.
3. [Mapping](Mapping.lean.inc) proves that the update preserves the closed set and has Lipschitz constant at most \(0.96\). It also proves that a fixed point is smooth at every order. [Banach](Banach.lean.inc) applies the contraction theorem to pairs of continuous functions on the compact interval.
4. [Existence](Existence.lean.inc) combines these results, discharges the input to [the reconstruction theorem](Integral.lean.inc) and proves the final counterexample.

## From the fixed point to the challenge

1. [Restore](Restore.lean.inc) proves the weighted mean cancels, differentiates the integral identities and recovers the integration constant at zero.
2. [Dirichlet](Dirichlet.lean.inc), [Estimates](Estimates.lean.inc) and [Bounds](Bounds.lean.inc) prove the estimates needed for the simple endpoint zeros, positive \(P\) and positive angular constant.
3. [Profile](Profile.lean.inc), [Reduction](Reduction.lean.inc) and [Flow](Flow.lean.inc) reconstruct the scalar derivatives, prove conservation of \(K\) and obtain the first-order system.
4. [Primitive](Primitive.lean.inc), [Data](Data.lean.inc), [Axis](Axis.lean.inc) and [Interior](Interior.lean.inc) construct the angular primitive and Gram matrix, verify the two independent axes with the correct one-sided derivatives and prove every required vacuum equation.
5. [Main](Main.lean.inc) combines those results. [Conflict](Conflict.lean.inc) shows that affineness on the closed interval forces the third derivative at zero to vanish.

## Reproduce the audit

1. With authorized access to the [pinned Physics Commons task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/dae5be249ad02623ba54ac2201d97532e498ae38/tasks/PC-003461), copy the complete `tasks/PC-003461` directory to `official/PC-003461` under this problem directory. The file `official/PC-003461/instruction.md` should be present. The task and generated files that incorporate its definitions stay in the ignored `official/` directory.
2. Use the [pinned Lean and Mathlib versions](#environment). The Lean toolchain must provide `lean`, `leanchecker`, `leanexport` and `nanoda_bin`. Set `PC3461_CACHE` to the parent directory of the Mathlib checkout if using a different cache location.
3. Run the following commands from the PC-3461 directory. The stored logs use paths relative to this directory.

~~~sh
python3 -B lean/verify.py
python3 -B lean/replay_export.py
~~~

The [first script](verify.py) checks the 11 files in the original research package, the wording in both official task descriptions and the registered theorem name and scope. It checks both copies of the challenge against a pinned SHA-256 digest. Its initial diagnostic intentionally tests the original template. The reported `sorryAx` and strict compilation error apply only to that template. The narrower command `python3 -B lean/verify.py --challenge` returns a nonzero status for it.

In a separate Lean process the script assembles the original definitions and the ordered `.lean.inc` fragments into `official/audit/Comparison.lean` in the Git-ignored task directory. It treats warnings as errors, checks the 35 printed dependency lists against the permitted axioms and uses `leanchecker` to replay the new declarations. All final results use only `propext`, `Classical.choice` and `Quot.sound`.

The [second script](replay_export.py) uses `leanexport` to export the two final theorems and all their dependencies. Lean's kernel replays the export starting with an empty environment. Nanoda checks the same export independently with the same axiom allowlist. The 301,586,946-byte export is temporary. The [replay log](results/export.txt) records the SHA-256 digest of the source and both exit codes.

### Environment

The local run used native macOS ARM64 Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The compiler and Mathlib checkout are cached under `~/Library/Caches/pc3461-lean`. The runner also accepts `PC3461_CACHE` pointing to a directory with a `mathlib` checkout and Lean 4.35.0 on PATH. The Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`, with all Git dependencies pinned by the challenge's Lake manifest and their compiled modules available from `lake exe cache get` in the checkout.

The challenge imports Mathlib. The official Linux V1 comparator additionally expects its prescribed container environment and a proof of the positive universal claim in `Solution.lean`. No such candidate was present. No comparator verdict or external submission is claimed.
