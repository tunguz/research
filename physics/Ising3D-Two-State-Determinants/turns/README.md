# Direction-dependent turns in the cubic Ising pressure

Lean proves that no constant two-state rule with a common internal action of proper cubic rotations, even after independent basis changes on the six directed rays, gives the reduced isotropic cubic Ising pressure. This includes the full uniform family with arbitrary complex straight, turn and reversal matrices and arbitrary complex multiplier.

Start with [Conclusion.lean](Turns/Conclusion.lean). Its theorems have no unproved certificate, expansion or stability inputs.

| Theorem in `Turns` | Conclusion |
| --- | --- |
| `no_common` | The scaled constant term of the formal log determinant differs from the pressure for every rule satisfying the stated symmetry after a ray gauge. |
| `no_uniform`, `no_uniform_match` | The uniform ten-parameter family fails over the complex numbers. The equivalent moment obstruction holds over any field of characteristic zero. |
| `quarter_excluded` | Direct proof at multiplier 1/4 using [fixed rational specialization](Turns/FixedMultiplier.lean), independent of the argument forcing an arbitrary multiplier to be rational. |
| `no_repeated` | The repeated-root chart over the completed algebraic closure at three is empty for every nonzero rational trace multiplier. |
| `common_discrepancy`, `common_cutoff` | A single finite order works for all such rules, gauges and multipliers. The first impossible order is even and at least 14. Its exact value is unknown here. See [CommonCutoff](Turns/CommonCutoff.lean). |

**Scope.** The 24 turning matrices can depend on direction subject to the common rotation action. The existence of a representation with completely independent turns remains open. The exclusion concerns one class of formulas and leaves D-finiteness of the cubic pressure undecided.

## What the equations mean

[Walk](Turns/Walk.lean) uses three integer displacement coordinates, six rays and two internal states per ray. The common straight and reversal matrices are A and C. The other 24 ordered pairs of rays carry independent two-by-two matrices. The row phase of a ray u is the Laurent monomial with displacement u.

[Identity](Turns/Identity.lean) defines the proposed identity as an equality of formal series

$$
\mu\,\operatorname{CT}_{z}\log\det(I-tDT)=F_3(t).
$$

[Pressure](Turns/Pressure.lean) takes the reduced isotropic pressure of the pinned Ising library and substitutes the square of the bond variable. [PressureBox](Turns/PressureBox.lean) proves the spin partition identity for free boxes and the coefficientwise infinite-volume limit of the normalized logarithm. The elementary spin and bond factors have been removed. These conclusions concern the formal high-temperature expansion. They make no assertion about convergence at criticality.

Theorem names below are relative to the namespace `Turns`. The predicate `Walk.Through N μ T` includes degree N. [The equivalence](Turns/WalkSpinCutoff.lean) with agreement of every series coefficient up to N includes the constant term. [The moment identity](Turns/Identity.lean) uses the negative sign from the formal logarithm.

## Unconditional results

| Result | Lean entry point |
| --- | --- |
| For 24 independent turns, complex existence is equivalent to number-field existence. Every exact complex realization has a rational, nonzero multiplier. | [numberField_iff](Turns/Results.lean), [Rational.identity_multiplier](Turns/RationalComplex.lean), [Walk.IsingIdentity.nonzero](Turns/Orders.lean) |
| Some finite cutoff suffices for all transition blocks and restricts the multiplier to a finite set of rationals. Both the cutoff and the set are existential. | [Rational.finite_jet and family_identity_iff](Turns/RationalJet.lean) |
| Any exact match has two distinct minimal zero-displacement relations in the determinant support. | [Walk.IsingIdentity.two_circuits](Turns/LogDetCircuit.lean) |
| For the reciprocal spinor family, a free multiplier gives agreement through 11 and impossibility through 12. At multiplier 1/4 the corresponding degrees are 9 and 10. Both bounds are sharp. | [Reciprocal.no_fit12 and no_quarter_fit10](Turns/ReciprocalExact.lean), [exists_free_fit and exists_quarter_fit](Turns/Reciprocal.lean), [spinor convention](Turns/SpinReciprocal.lean) |
| With scalar straight and reversal blocks, three arbitrary axis matrices with the adjugates on the three opposite turns fail by degree 18. The same holds for six independent scalar axis turns. Each negative row may independently carry either sign. | [Axis.adjugate18 and scalar18](Turns/AxisTheorem.lean), [sign definition](Turns/AxisRelabel.lean) |
| Two upper triangular channels with equal layer invariants, common scalar straight diagonal, zero reversal diagonal and uniform sign also fail by 18. Their upper right entries are unrestricted. | [Axis.triangular18](Turns/Frontier.lean), [layer definitions](Turns/AxisTriangular.lean) |
| A common change of internal basis for each proper rotation, after allowing independent basis changes on the six rays, reduces exactly to the uniform, nonreciprocal spinor and nontriangular cyclic cases. | [common_iff](Turns/Results.lean), [common_finite_iff](Turns/Frontier.lean), [rotation definition](Turns/CubeClassification.lean) |

The mixed-sign axis bound improves the earlier degree 22 to **18**. The two [negative](Turns/AxisMMinus18Proof.lean) and [positive](Turns/AxisMPlus18Proof.lean) mixed-sign certificates use weighted degree 32 in the auxiliary polynomial calculation. Weighted degree is distinct from pressure order. Lean verifies the generators and their integer combinations, then [applies both certificates](Turns/AxisExact.lean). Cyclic relabeling covers the eight assignments. The all-negative convention also has a [degree-16 certificate](Turns/AxisUniform.lean). Sharpness of the axis bound is open here.

## Exact interpolation and its limits

Here A is the identity and C is zero. The [96 variables](Turns/UnitBlocks.lean) are all entries of 24 turn matrices.

* [Lift.pressure74_smooth](Turns/LiftRank.lean) gives algebraic complex parameters at multiplier 1/4 matching the actual pressure through degree 74 with Jacobian rank 36. Odd coefficients vanish. The argument uses an integral exponential, a binary calculation and a lift. It does not require a table of cubic-pressure coefficients through 74.
* [Lift.pressure74_local](Turns/LiftDimension.lean) gives a local chart for the match. Its free coordinate lies in a 60-dimensional complex kernel. The inverse restricted to this slice has the kernel inclusion as its strict derivative at the center. These are parameter dimensions before quotienting by changes of basis.
* [Lift.pressure_dominant148](Turns/LiftInterpolation.lean) and [Lift.pressure_generic_rank148](Turns/LiftRank.lean) prove algebraic independence of the 73 output coefficients of degrees 4, 6, …, 148 and generic rank 73. [Lift.pressure_rank_bound](Turns/LiftRank.lean) bounds the rank by 73 for any length of this list. Dominance leaves open whether the particular Ising target can be attained through 148.

### Finite agreement can be misleading

[Lift.false_fits_near_quarter](Turns/LiftCutoff.lean) proves that for every multiplier sufficiently close to 1/4 except 1/4 itself, there is a fit through **75**, and some single finite order rules out every such multiplier for every choice of transition blocks. Indeed, the chart permits a small rescaling of the target to compensate for the change in multiplier. The finite set of possible exact multipliers is isolated, so a sufficiently small punctured neighborhood contains none of them.

Theorem `Lift.rational_false_fits` gives the explicit sequence of multipliers

$$
\mu_n=\tfrac14+\frac{1}{n+1}
$$

for all sufficiently large natural n. Thus a universal cutoff that implies exact agreement for the same parameters with a free multiplier must be **at least 76**. The argument gives no effective value for the first failing coefficient and leaves the full identity at exactly 1/4 open for independent turns.

## The three alternatives in the common-action theorem

The common-action assumption allows a different gauge on each directed ray. After that gauge change, each proper cubic rotation acts by one internal change of basis shared by all rays. The assumption is essential. It does not follow from the invariance of the pressure alone.

| Alternative | What Lean checks | Entry point |
| --- | --- | --- |
| General spinor turns | Some parameters match through 13. No parameters match through 14, even with a free multiplier. | [SpinCertSharp.fit_iff](Turns/SpinCertSharpFit.lean) |
| Nontriangular cyclic turns | No exact match. A uniform finite cutoff exists for this branch. | [CycleResidue.no_complex and finite](Turns/CycleResidueExclusion.lean) |
| Triangular cyclic turns | Deleting the off-diagonal entries preserves every moment and gives a uniform rule. | [moments_uniform_of_match](Turns/CommonUniform.lean) |
| Uniform turns with zero reversal | No exact match over any characteristic-zero field. A common finite cutoff exists over the complex numbers. | [Reversal.no_back_match and no_backtracking_finite](Turns/ReversalNoBack.lean) |
| General uniform turns | All three prime-three cases are excluded, including the straight branch at a repeated eigenvalue. | [no_uniform and quarter_excluded](Turns/Conclusion.lean) |

The [spinor certificate](Turns/SpinCertSharpCheck.lean) compares normalized walk moments against the normalized pressure coefficients. A polynomial combination of the residuals gives a nonzero integer times the cube of the fourth moment. That moment cannot vanish in a pressure match. A [separate construction](Turns/SpinCompute.lean) gives the match through 13, so the obstruction order is sharp for this family.

In the [cyclic proof](Turns/CycleResidueExclusion.lean) the diagonal straight and reversal matrices are unrestricted. The turn matrix has nonzero product of its two off-diagonal entries. The descent keeps that product nonzero. The polynomial identities at the prime three give a short list of possibilities. The [two-active-axis calculation](Turns/CycleBothIntegration.lean) uses a backward recurrence at arbitrary ideal precision. With [one active axis](Turns/PrecisionEndpoint.lean), uniform control of the Laurent tail lets the proof extract the coefficients at degrees −2, −3 and −9. A bound only for each individual summand would not justify that extraction.

## The uniform reversal argument at three

The formal walk uses A for straight transitions, B for turns and C for reversals. In some files D denotes the reversal block. The pressure multiplier is μ. After descent to a nonzero rational multiplier q the normalized rooted trace equations use Q = −2/q. The proof works in the completed algebraic closure of the 3-adic numbers. No bound on the ramification is assumed.

1. [Normalization](Turns/ReversalPolesReduce.lean) applies a single scale to all orders. [The valuation split](Turns/ReversalPolesVal.lean) treats the divided degree-18 polynomial before taking residues. [The walk proof](Turns/ReversalWalkCube.lean) checks the identity with numerator equal to the eighteenth trace minus the cube of the sixth trace. The divisor is three.
2. [Rooted rows](Turns/ReversalWalkRows.lean) are derived from the walk, including the rows at 18 and 22. The [transcription](Turns/ReversalFiniteTranscription.lean) and the [seven memberships](Turns/ReversalFinitePrimary.lean) are both checked. The argument uses rows through 24 plus the cube-root row at 30. It drops the earlier pressure inputs at 26 and 28. See [degree 22](Turns/Pressure22.lean), [degree 30](Turns/Pressure30.lean) and [the reduced list](Turns/Pressure22Trim.lean).
3. The [zero](Turns/ReversalPolesChartFinite.lean) and [nonzero](Turns/ReversalPolesRadDone.lean) reversal charts give two strata and seven isolated points. On the nonzero chart six successive-cubing calculations suffice. The [multiplicative norm](Turns/LaurentNorm.lean) is defined using an integral lift. Reduction of the logarithmic derivative alone would lose information in characteristic three. This rules out the [isolated points](Turns/ReversalNormExclude.lean) and [unit scale](Turns/ReversalUnitStraight.lean).
4. For the **first pole**, the [all-orders expansion](Turns/ReversalFirstReduction.lean) forces a shared eigenvalue, in one of two orientations. The [shorter table](Turns/ReversalSharedRemaining.lean) uses just eight even orders from 4 through 18. The proof uses the theorem `shortTables`. The older `Remaining` predicate for the longer table is unnecessary. The [two charts](Turns/ReversalShared.lean) use weighted changes of variables and a finite certificate for the incompatible inequalities.
5. For the **third pole**, [the one-axis construction](Turns/ReversalMomentFinal.lean) combines an analytic root for the lower term with a finite calculation at the next weight. [The two-axis term](Turns/ReversalMomentAxisFaceSum.lean) and [the summable tail](Turns/ReversalMomentSummable.lean) are included. The estimates hold for arbitrarily large moment orders.
6. For the **second pole**, the [repeated-root reduction](Turns/ReversalRepeatEnd.lean) forces exact repetition and a strict second scale. [Transfer back to the original matrices](Turns/ReversalNecComplex.lean) shows that A−C must have a nonzero repeated eigenvalue and a nonzero square-zero part. The commutator of A and C must be invertible. [The mixed-branch proof](Turns/ReversalMixedFinish.lean) compares the actual projected sums at every precision. It forces the residue of the rescaled turn coordinate B to vanish.
7. For the straight branch of the second pole, [Taylor.identities](Turns/ReversalStraightComplete.lean) supplies all four inputs to [the final implication](Turns/ReversalStraightIdentities.lean). The proof of [the first two principal parts](Turns/ReversalStraightFirstFace.lean) includes arbitrary radial orders. The [signed projection](Turns/ReversalStraightActive.lean) acts on polynomials in inverse active variables. The two evaluations at zero and one are valid there. [Uniqueness from the Euler derivative](Turns/ReversalStraightSigned.lean) is applied in characteristic zero, before reduction.

### Why the straight-branch calculation holds at every order

The two truncation arguments use the following quantifiers. In both, the parameter monomial is fixed first. A single common cutoff can be chosen for finitely many such monomials.

* For a parameter exponent vector d, [Jet.stable_F_at](Turns/ReversalStraightFluxPhysical.lean) uses a finite logarithm of length N with \(N\ge 4\sum_i d_i+2d_5+1\). It computes the required coefficient for **every** thermal order n. The [physical Taylor identity](Turns/ReversalStraightTaylorPhys.lean) and [transfer of the logarithm](Turns/ReversalStraightFlux.lean) prove the bound. This gives both the [growth estimate](Turns/ReversalStraightGrowthStable.lean) and the [signed identity](Turns/ReversalStraightGrowthLogFinish.lean).
* On changing scales, the [comparison of the two determinants](Turns/ReversalProjectionFlux.lean) retains precision N. The [removed factors](Turns/ReversalPolesObserve.lean) have vanishing projected logarithms. The [original](Turns/ReversalPolesOldRead.lean) and [marked](Turns/ReversalPolesSpatialMarked.lean) projections read the two sides. The [transfer proof](Turns/ReversalPolesTransfer.lean) can enlarge an intermediate window for a given order. [Stabilization of the marked rows](Turns/ReversalPolesMarkStable.lean) brings the comparison back to one window for every order.
* In particular, [Jet.Stable.at_degree](Turns/ReversalPolesStable.lean) proves that \(N>\sum_i b_i\) and \(t\ge 3N\) suffice at monomial b, simultaneously for all longitudinal orders. Here t denotes a second truncation index. [The four marked coefficients](Turns/ReversalStraightResonanceEnd.lean) are extracted from the same logarithm by [choosing a common finite window](Turns/ReversalStraightSubstituteFinal.lean). No uniform bound over all parameter monomials is assumed.

[The reduction](Turns/ReversalReduction.lean) is an equivalence for each nonzero rational multiplier. Its converse divides by the nonzero scale before specialization. Theorems about a single cutoff use the Noetherian argument in [RationalJet](Turns/RationalJet.lean). These results give no numerical upper bound for that cutoff.

## Reproduction

Run from the `turns/` directory with Python 3 and the pinned Lean toolchain available through Lake.

```sh
./check.sh
```

[The manifest](lake-manifest.json) pins the same Ising library and Mathlib revisions used by the Magnetization formalization. The magnetization theorem is not assumed. A first build may need the network for upstream dependencies. [The driver](scripts/check_lean.py) uses Lake for the dependencies and replays each project module in its own Lean process. It checks source and transitive dependency hashes, the toolchain and package pins, and the output file hash before reusing a successful project build. To start from an empty project cache, use a fresh extraction. The archive contains no compiled Lean modules.

With three concurrent workers, several memory-intensive checks can overlap. One worker reached about 43 GiB of resident memory in development. On machines with limited memory, use `TURNS_JOBS=1 ./check.sh` and allow headroom for the operating system. The exact checks can take a long time. For a partial replay, `./check.sh CommonUniform` checks the spinor and cyclic reductions and their dependencies. Specifying modules skips the full audit.

[The audit](Audit.lean) checks that every project module is imported and follows the dependencies of every declaration in those modules, including private declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. A clean axiom audit also accepts theorems with explicit hypotheses. Read the declarations at the linked entry points to see their scope. The audit also traces the proof terms of the three main exclusions to check which arguments each uses. [Verification output](verification.txt) records the replay and source hashes.

[Optional regeneration instructions](REGENERATE.md) describe the external programs for generating or comparing witnesses. Python, C++ and computer algebra output supply candidate data. The Lean proof uses exact arithmetic to check the data and the connection to the walk equations.
