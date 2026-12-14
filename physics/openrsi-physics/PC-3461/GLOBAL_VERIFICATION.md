# Global negative-Λ classification in Lean

Fix \(\Lambda<0\). [Catalog.classification](lean/CatalogResolution.lean) gives three bijections on isometry classes. Here is how to read the parameter spaces.

* An ordered profile is a triple \(X=(g,p,K)\) in [Negative.Admissible](lean/NegativeClassification.lean). This means that the normalized smooth two-axis equations have a solution starting at \(G=g,\ P=p,\ Q=0,\ Q'=1\). In particular \(0<g<1,\ p>0,\ 0<K<32/729\).
* [The opposite triple](lean/CatalogPoints.lean) \(X^\ast\) uses \(G,P\) at the other axis and the same \(K\). It exists, is unique and satisfies \((X^\ast)^\ast=X\).
* A label consists of the positive order \(m\) and a unit \(q\bmod m\), including the single residue at \(m=1\). The two angular conventions are linked to the ordered profile.

| Geometric equivalence | Parameter quotient |
|---|---|
| Isometry of \((H,\gamma,h)\) | \((X,m,q)\sim(X^\ast,m,q^{-1})\) |
| Isometry of the full Gaussian-null product | The same simultaneous exchange |
| Isometry between nonempty open subsets of the products | \(X\sim X^\ast\) |

These are [actual maps with inverses](lean/CatalogQuotient.lean) between Lean quotient types. Every admissible triple is realized on every permitted quotient. Different choices made during reduction give the same class. This is an implicit classification. [Match.classification](lean/MatchResult.lean) replaces admissibility by countably many analytic tests, and [Catalog.realize and Catalog.describe](lean/NegativeGeometry.lean) give their geometric meaning. The [status report](NEGATIVE_PROGRESS.md) describes which branches have been counted.

## The geometric input

[Catalog.Input](lean/CatalogInput.lean) packages a Hausdorff space \(H\), a continuous effective two-torus action, [smooth centered metric charts](lean/NormalMetric.lean), a one-form, a compact simply connected locally path connected covering space surjecting onto \(H\), and the equation
\[
 \operatorname{Ric}(\gamma)_{ij}
 =\tfrac12h_i h_j-\tfrac12(\nabla_i h_j+\nabla_j h_i)+\Lambda\gamma_{ij}.
\]
[The coordinate formula](lean/IntrinsicChart.lean) uses matrix inversion, Christoffel symbols and derivatives of the metric and one-form. [The hypothesis](lean/CreatedScalar.lean) tests the formula in every smooth spatial coordinate germ with invertible differential. The charts are local homeomorphisms from a real three-dimensional model space, centered at each point. Smoothness of the torus action is joint in lifted angles and spatial positions. Setting the group element to zero gives the transition conditions on overlaps. Invariance includes both fields. The input does not specify an orbit interval, a choice of generators, regular-axis expansions, a scalar potential or a profile.

The cover assumption holds for the \(S^3\) universal cover in the [question](sources/PC-003461.json). Its abstract formulation suffices to recover a lens space and the explicit spherical covering. [Original.intrinsic](lean/OriginalResolution.lean) and [Original.solution](lean/OriginalEquivalence.lean) allow arbitrary type universes. The quotient presentation bundles small types for \(H\) and its cover.

Write \(V,R\) for the two real coordinates on the Gaussian-null product. In the given charts [the metric](lean/OriginalMetric.lean) is
\[
 2\,dV\,dR+2R\,dV\,h+R^2F\,dV^2+\gamma,\qquad
 F=\Lambda+\tfrac12(|h|_\gamma^2-\nabla_i h^i).
\]
[Original.five_iff](lean/OriginalEquivalence.lean) identifies the spatial equation and this formula for \(F\) with a smooth [Lorentzian Einstein completion](lean/NullAmbient.lean) on the whole product. The coefficient is [smooth and invariant](lean/CreatedInvariant.lean). The five-dimensional [Ricci contraction](lean/RicciScale.lean) is tested on arbitrary vectors with every dual frame, and existence of such a frame is part of the predicate. The Killing property, horizon normal and zero acceleration at \(R=0\) are [explicit identities](lean/OriginalHorizon.lean). [Nonstaticity](lean/OriginalNonstatic.lean) follows from a nonzero component of the Frobenius three-form off the horizon over free orbits.

For the converse, the [null-frame calculation](lean/NullEquations.lean) at \(R=0\) uses the spatial and mixed components of the five-dimensional Ricci tensor. [Null.Vacuum5.vacuum](lean/NullInduced.lean) pulls this calculation into every permitted spatial chart. Thus there is exactly one coefficient \(F\) giving an Einstein metric of this Gaussian-null form when the horizon equation holds.

## How the reduction and reconstruction fit together

1. [Normal charts](lean/NormalResult.lean) come from the local geodesic equation and inverse function theorem. [Local slices](lean/ActionResult.lean), [circle-valued lifts](lean/LineLift.lean) and the [interval argument](lean/LineResult.lean) give [the orbit diagram](lean/LineAction.lean). Interior stabilizers are trivial. Each endpoint has a primitive circle stabilizer. This argument includes the exclusion of exceptional orbits.
2. [Horizontal sections](lean/WalkTrack.lean) supply a proper-distance coordinate. The [Cartesian regularity proof](lean/PolarResult.lean) and [boundary analysis](lean/WalkBoundary.lean) provide the one-sided smooth volume coordinate and regular collapse. [Intrinsic reduction](lean/IntrinsicVacuum.lean), [change of radial variable](lean/DistanceResolution.lean) and the [section equations](lean/SectionReduction.lean) recover the orbit problem. The [trace argument](lean/SectionTrace.lean) excludes zero rotation for this sign. The [negative-sign reduction](lean/NegativeClassification.lean) then gives the scalar system and nonzero twist.
3. [Signed collapsing vectors](lean/OrbitFrame.lean) determine the normalized angular basis. The [constructed comparison](lean/BridgeBuilt.lean) identifies the determinant order, the period lattice, the kernel and the actual homeomorphism to the quotient. [Smooth lifts through the axes](lean/RimResult.lean) allow [both pullbacks](lean/OriginalMaps.lean) in all charts. The normalized metric pulls back to \(-\Lambda\) times the input metric. The inverse comparison carries the reciprocal factor.
4. Starting with a triple, [Catalog.models](lean/CatalogEndpoints.lean) passes from a unit left slope to an interval of length two. [Uniqueness](lean/NegativeUniqueness.lean) determines even the slope after this choice. [Full metric reconstruction](lean/GlobalResolution.lean) and the [quotient atlas](lean/CreatedAtlas.lean) produce smooth data with an effective torus action. [Created.einstein](lean/CreatedEinstein.lean) and [Created.vacuum](lean/NullResult.lean) establish the field equations. [Catalog.build_code](lean/CatalogConstruction.lean) proves that reading the data back gives the original parameter class.

## Isometry and Kerr recognition

The [pair](lean/SourcePairData.lean) and [spacetime](lean/OriginalFamilies.lean) isometry predicates require homeomorphisms with smooth local coordinate representatives and the indicated pullback equalities. They impose no constraint on how an isometry acts on the torus, axes or horizon. [Local comparisons](lean/OriginalLocal.lean) use open partial homeomorphisms. An isometry defined near a whole compact section at \(V=V_0,\ R=0\) already detects the global class. A small patch through any chosen point, including an axis, detects precisely the local class.

[The regular-patch argument](lean/AdSLocal.lean) identifies the leaf directions from curvature. [Continuation](lean/GlobalOverlap.lean) and the [two profile cases](lean/ThroatResult.lean) handle varying and constant warp separately. In the constant case the proof uses [the homogeneous action](lean/ThroatConstant.lean) and [unitary conjugacy](lean/LensHomogeneous.lean). The global classification does not require assuming the isometry is equivariant. On the **entire** Gaussian-null product, [each individual isometry](lean/SourcePairIndividual.lean) has the form
\[
 (V,R,y)\longmapsto(cV+d,R/c,\varphi(y)),\qquad c\ne0,
\]
with \(\varphi\) a horizon-pair isometry. Local base transformations have additional freedom. These conclusions refer to this product, without a choice of maximal analytic extension.

For a fixed local geometry and a fixed fundamental-group order \(m\), [Catalog.same_local](lean/CatalogResolution.lean) characterizes exactly the set counted by [Catalog.asymmetric and Catalog.symmetric](lean/CatalogLabels.lean). The order is \(m=|\pi_1(H)|\). Writing \(\varphi_{\rm E}\) for Euler's totient, the count is
\[
 \begin{cases}
 \varphi_{\rm E}(m) & X\ne X^\ast,\\[2mm]
 (\varphi_{\rm E}(m)+\#\{q\in(\mathbb Z/m)^\times:q^2=1\})/2 & X=X^\ast .
 \end{cases}
\]
Equality of the two endpoint pairs is exactly the second case. The count concerns quotients of one local profile. The oscillation order of a branch is a different integer.

[The Kerr criterion](lean/CatalogKerr.lean) is
\[
 K=4gp(1-g)(p-g).
\]
It is invariant under axis exchange and equivalent to [global recognition](lean/CatalogResolution.lean) as well as [local recognition](lean/CatalogInput.lean) through any given point. The comparison family is given by the [physical double-root conditions](lean/KerrPhysical.lean) and the [Kerr–Schild quadratic form](lean/KerrSchild.lean). [Kerr.completion](lean/KerrCompletion.lean) identifies the scaled near-horizon pullback with a joint analytic extension through the limit in disk coordinates. At nonzero scale the formula is compared where the angular branch is defined and the ambient radius is positive. This calculation concerns the near-horizon limit. It makes no assertion about extending a new throat to a black-hole exterior.

[Catalog.family](lean/CatalogFamily.lean) uses the [original fixed point](lean/Existence.lean.inc). It constructs genuinely non-Kerr data at every negative cosmological constant and every lens label. No nonempty spacetime patch matches any physical Kerr model under the normalized comparison. All labels of this witness are locally equivalent, and distinct labels give globally distinct geometries.

## Reproduction and scope

Using the [authorized pinned environment](lean/README.md#reproduce-the-audit), run from PC-3461

~~~sh
python3 -B lean/verify_global.py
~~~

The [combined replay](lean/results/global.txt) used existing compiled objects. The [runner](lean/verify_global.py) regenerates the comparison with the registered task, compiles the global dependency graph in a fresh private directory with warnings treated as errors, checks individual axiom reports, runs the Lean kernel replay and exports the audited declarations for independent Lean and Nanoda replay. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The formalization uses explicit smooth charts, coordinate derivatives and homeomorphisms. The physical interpretation of the chosen Gaussian-null form and Kerr–Schild conventions is described in [the geometry note](GEOMETRY.md). The formal [registered target](FORMAL_SCOPE.md) is narrower. It asks for a universal affine conclusion which the example disproves. No official verdict is claimed. [NegativeBranches](lean/NegativeBranches.lean) also includes the [component counts for branches attached to Kerr](lean/CatalogCounts.lean), [exclusion near Kerr](lean/CatalogResidual.lean), [fixed-level arcs](lean/BifurcationFixed.lean) and [bounds on the non-affine supremum](lean/OrderMaximum.lean). The full enumeration remains open. Positive-\(\Lambda\) isometry arguments and the [high-order analytic results](ADS_HIGH_ORDER_GUIDE.md) use separate written proofs.

The [spacetime continuation argument](SPACETIME_AUDIT.md) goes beyond this Lean replay. It constructs a complete extension and classifies descent of individual local isometries. The uniqueness assertion there concerns connected, geodesically complete, time-orientable, chronological real-analytic extensions containing the whole Gaussian-null product. These extra hypotheses play no role in the compact-section result. The [positive-sign comparison](POSITIVE_AUDIT.md) separately tracks the signs and permutation of the original Kerr rotation planes.
