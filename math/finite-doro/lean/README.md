# Finite Doro in Lean

On 11 December 2026, Lean checked the finite Doro theorem with **no
remaining classification or recognition hypotheses**. Every finite
Moufang loop with trivial nucleus has trivial commutant.

[The final theorem](cfsg/scripts/Full.lean) is
`Doro.Imported.finiteDoro_of_full_cfsg : Doro.FiniteDoro`.
A [fresh import](cfsg/scripts/CheckFull.lean) checks the
[expanded statement](DoroPilot/Statement.lean). Its axiom list consists
of `propext`, `Classical.choice` and `Quot.sound`. The
[Lean 4.36 verification](cfsg/README.md#end-to-end-verification)
rechecks both upstream proof terms and also compiles both source files
against imported dependencies. It uses compiled CFSG libraries and
their axiom summaries. The entire upstream classification development
has not been independently replayed.

On 12 December the [independent Rust replay](cfsg/CATALOGUE_REPLAY.md)
confirmed the proof from the classification statement and the sporadic
outer automorphism bound to finite Doro. The original proof passed
with raised checker limits. A version with four shorter certificate
computations passed with the stock checker. A clean export matched all 57,991
dependencies of its statement. The [source-only run](cfsg/SOURCE_REBUILD.md)
continues from initially empty build directories. Its
[coverage report](cfsg/source-checks-2026-12-11/progress/progress.json)
counts only source-built modules. Earlier export checks of Glauberman’s
Z*, Feit–Thompson and the implication from Q0 passed in three checkers.

The formalization follows the paper *The commutant of a finite Moufang loop
with trivial nucleus* (draft of 6 December 2026). The
[CFSG integration](cfsg/README.md) imports Glauberman’s Z* and
Feit–Thompson, proves the involution obstruction for Liebeck recognition,
checks [every Lie index](cfsg/DoroIntegration/Catalogue.lean) and proves
[the split D₄ automorphism calculation](cfsg/DoroIntegration/D4Structure.lean).
The classification theorem and sporadic outer bound discharge the final
two arguments of [the catalogue theorem](cfsg/DoroIntegration.lean).
Liebeck recognition, its Hall formulation and Theorem 3.4 (`Q0`) are
also proved without extra hypotheses in the full build.

## Standalone mathlib package

The standalone package keeps a five-premise interface for use with
mathlib alone. For the unconditional theorem, use the
[separate build instructions](cfsg/README.md#reproduce-the-checked-target).

[Proof map and exact inputs](RECOGNITION.md) · [Final implications](DoroPilot/FiniteDoroCFSG.lean) · [Paige isomorphism](DoroPilot/GraphTranslationLoop.lean)

Toolchain: Lean `v4.37.0-rc2` with Mathlib `v4.37.0-rc2` (see `lean-toolchain`, `lakefile.toml`).

## Build and check

```bash
lake exe cache get      # download prebuilt Mathlib (first time only)
lake build              # build the main library
lake env lean scripts/CheckRecognition.lean
lake env lean scripts/Axioms.lean
LEAN_NUM_THREADS=3 lake env leanchecker -v DoroPilot   # replay the project modules in Lean's kernel
```

`scripts/Axioms.lean` prints the axioms used by each main result. Every result
depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No
`sorryAx` appears. The sources contain no `sorry`, no `admit`, and no `axiom` declarations.

On 11 December, independent kernel replay covered all 120 project modules,
including the public entry point. The audit covered 564 distinct declarations.
A fresh public import checked both recognition statements, the Q0 and loop conclusions,
and the graph-class bound at `ZMod 2` and `ZMod 3`.

## Theorem 3.4 and the classification input

**Two build targets.** [The recognition proof map](RECOGNITION.md) explains the
five inputs of the standalone theorem. The [separate Lean 4.36 package](cfsg/README.md)
tracks the checked specializations and the proofs for the actual finite
simple group list. The proof needs the independent class and
automorphism facts alongside the list. The [public signatures](scripts/CheckRecognition.lean)
check that none of the inputs to `finiteDoro_of_cfsg` is a triality recognition
or loop-classification hypothesis.

**What changed.** For moving triality on a finite nonabelian simple group,
Lean proves that both generators are outer. A translation conjugate to its
rotation must cube to one. Z* and even order supply an involutory translation,
so the rotation moves an involution class. Since the rotation is also a
commutator of order three modulo inners, the family data single out the split
projective D₄ model. Lean matches the ordered generators across the group
isomorphism using the ordinary outer structure and graph-field involution theorem.
[Outer generators](DoroPilot/OuterTriality.lean) · [Class obstruction](DoroPilot/DiagonalTriality.lean) · [Family split](DoroPilot/SimpleGroupList.lean) · [Recognition](DoroPilot/CFSGRecognition.lean)

The concrete group acts on the four hyperbolic planes with form
`x₀x₄ + x₁x₅ + x₂x₆ + x₃x₇` before taking the quotient by scalar signs.
Lean proves that the pure graph coset of the inner group has exactly two
inner classes of involutions over every finite field. Explicit root words
exclude the second class and nonidentity field twists. Factorization by the
centralizers of two graph reflections gives conjugacy of the pair.
[Two-class theorem](DoroPilot/D4GraphClasses.lean) · [Graph-field correction](DoroPilot/D4StandardTables.lean) · [Factorization](DoroPilot/D4Factorization.lean) · [Conjugating the pair](DoroPilot/D4Recognition.lean)

**Doro’s identification.** Over any field, Lean constructs the order-three diagram
rotation and diagram reflection on the projective group. The automorphisms act on
the positive and negative simple root families with their given field parameters.
The eight root families generate, so those actions determine both automorphisms.
Lean computes the full translation set and proves a bijection from the projective
norm-one Zorn octonions onto it. If `f` is this bijection, then `f(1) = 1` and

```text
f(xy) = ρ(f(x))⁻¹ f(y) ρ²(f(x))⁻¹.
```

The proof checks the related triples of root matrices directly on Zorn
multiplication, proves transitivity on norm-one vectors, and identifies the
kernel of the projective action with the center `{I, −I}`. The two scalars
coincide exactly in characteristic two. The scalar product of the actual simple
roots recovers Mathlib’s D₄ Cartan matrix. The subtype of translations carries its
own Moufang loop instance with the group expression above as its multiplication.
`(standardGraph F).paigeIso` gives the multiplicative equivalence over every field.
[Loop isomorphism](DoroPilot/GraphTranslationLoop.lean) · [Cartan matrix](DoroPilot/D4Cartan.lean) · [Translation equivalence](DoroPilot/D4GraphIdentification.lean) · [Root triples](DoroPilot/D4RootTriples.lean) · [Generation](DoroPilot/D4Pinning.lean) · [Transitivity](DoroPilot/D4Transitivity.lean) · [Projective kernel](DoroPilot/D4ProjectiveKernel.lean)

**The nonsimple branch.** In a finite nonabelian group simple under the triality
action, the minimal normal factors either give an ordinary simple group or an
equivariant copy of `T³` for a finite nonabelian simple `T`. Lean proves this
dichotomy, including the exclusion of disjoint rotation orbits, then constructs the
translation model of the coordinate triple. This discharges the other branch of
the former premise `FiniteSimpleTrialityClassification`.
[Dichotomy](DoroPilot/DoroNonsimple.lean) · [Splitting argument](DoroPilot/SplittingTriality.lean) · [Coordinate model](DoroPilot/CoordinateModel.lean)

**Source of recognition.** Hall’s Theorem 3.4 states the finite ordinary-simple
group-and-frame result and attributes the group identification to Liebeck’s Proposition
and the conjugacy class of the complement to his Theorem 4.1. Lean verifies
Hall’s hypotheses directly for the split extension, even if the original action
has only been assumed nontrivial. In particular, its distinguished involution
class generates, two reflections with distinct images in `S₃` have product of
order three, and the external `S₃` is a complementing subgroup. A separate
argument restricts the recognized isomorphism to the base and the complement,
then aligns the ordered generators of the graph subgroup. Grishkov and
Zavarnitsine’s *Lagrange’s theorem for Moufang loops*, Lemma 4, gives an
alternative automorphism formulation. The [converse](DoroPilot/HallConverse.lean) now
proves equivalence of the two recognition formulations. They are intermediate
theorems on the new route.
[Hall hypotheses](DoroPilot/HallTriality.lean) · [Restriction to the factors](DoroPilot/SplitRecognitionTransport.lean) · [Diagram subgroup](DoroPilot/D4DiagramFrame.lean) · [Hall, Theorem 3.4](https://users.math.msu.edu/users/halljo/research/turkey.pdf#page=6) · [Liebeck](https://doi.org/10.1017/S0305004100067025) · [Grishkov–Zavarnitsine, Lemma 4](https://doi.org/10.1017/S0305004105008388)

**The reductions checked in Lean.**

1. The kernel formulation `Q0` is equivalent to the faithful formulation with the
   actual characteristic subgroup `O₃(G)`. In the faithful image, Lemma 3.2 makes
   every other prime core central and fixed by the frame. A least subnormal subgroup
   outside their common central, frame-fixed overgroup would have to be nilpotent or
   perfect with simple central quotient. Its Sylow subgroups exclude the nilpotent
   case. This gives the requisite consequence of generalized Fitting theory and
   proves the faithful zero-core theorem for solvable groups. Its kernel form even
   holds when the action image of `G` on the finite module is solvable.
   [Faithful image](DoroPilot/FaithfulQ0.lean) · [Subnormal subgroup argument](DoroPilot/ComponentDetection.lean) · [Solvable case](DoroPilot/ZeroCore.lean)
2. Distinct components commute. For an orbit of components under the frame, their
   product is perfect and its central quotient is `S`-simple. A stationary frame
   action on the quotient lifts to a stationary action on the perfect group. The
   label-support lemma and cyclicity then handle these components.
   [Component commutation](DoroPilot/ComponentCommutation.lean) · [Orbit product](DoroPilot/ComponentOrbit.lean) · [Marked module](DoroPilot/ComponentQ0.lean)
3. In each moving model the translations of order prime to three and their frame
   conjugates generate the central quotient. In the group case simplicity gives
   generation. In the Paige case every projective norm-one Zorn matrix is a product
   of two elements whose squares are one. Lean proves this over every field. The
   cube of each lifted conjugate translation fixes the mark. This gives a subgroup
   fixing the mark and surjecting on the central quotient. Perfectness makes it the
   entire orbit product. Cyclicity gives trivial action on the full module.
   [Concrete models](DoroPilot/ClassifiedGeneration.lean) · [Quotient generation](DoroPilot/TrialityGeneration.lean)

## Proof of Lemma 5.1

1. For `c ∈ C(L)` the associator convention is `(ca)b = (c(ab))z`. Lean proves
   `z ∈ Z(⟨c,a,b⟩)` and `z³ = 1` for any Moufang loop. The proof reduces centrality to
   identities on the generators and checks each equational step in Lean. Prover9 found
   the derivations. The checked-in certificate suffices for the build. To reproduce the
   proof search with LADR 2009-11A, run `python3 scripts/regenerate_associator.py --check`.
   [Centrality](DoroPilot/AssociatorCentrality.lean) · [Certificate](DoroPilot/AssociatorCertificate.lean)
2. Put `e = h(c)` for an inner mapping and let `a` have 3-power order. In the quotient of
   `⟨c,a,e⟩` by its central associator, the three generators associate. The finite Moufang
   theorem makes this quotient a group. Both `c` and `e` stabilize cubing, so the quotient
   is a 3-group. Powers of central translation act on the fibers. This proves that the
   intrinsic multiplication group is a 3-group and the subloop has 3-power order.
   [Cubing](DoroPilot/CubeStabilizer.lean) · [Finite Moufang theorem](DoroPilot/MoufangGeneration.lean) · [Central quotient](DoroPilot/CentralQuotient.lean)
3. For an embedded subloop whose intrinsic multiplication group is a 3-group, Lean proves
   that its translations on the finite ambient loop also generate a 3-group. This places
   each pair `L_c, g L_c g⁻¹` in a conjugate of a 3-subgroup. The formal Baer–Suzuki theorem
   then gives the result for the full normal closure. [Relative multiplication](DoroPilot/RelativeThree.lean) · [Conjugate pairs](DoroPilot/ConjugatePairs.lean) · [Baer–Suzuki](DoroPilot/BaerSuzuki.lean)

## What is formalized

| Paper | Lean | File |
|---|---|---|
| Criterion (1), with the direct derivation in §2 (`h = vg`, `Θ = mρ²`, `Θ'⁻¹ = τ_{m'}`, `u = (g^{ρ²})⁻¹`) | `key_identity`, `triId_mul_iff`, `admissible_iff` (ambient group), `admissible_iff_opNorm` (module form, with `V ⋊ 𝔾` built as a `SemidirectProduct`) | `Criterion.lean`, `Module.lean` |
| `m, m^ρ, m^{ρ²}` commute, `m^σ = m⁻¹` (cited from GZ09 §3 Lemma 2) | `translations_commute`, `tr_conj_σ`; derived from the definition, with no citation needed | `Criterion.lean` |
| `τ_m³ = 1` | `tau_cube` | `Criterion.lean` |
| `(τ_m, σ)` is a new triality on `G`, and admissible modules stay admissible (cited from GZ, Lemma 3) | `norm3_tau_of_mem` (criterion (1) applied to `V = G`); `tauFrame`, `isTriality_tauFrame`, `le_commS_tauFrame` (`G = [G, S_m]`), `admissible_tauFrame` | `TwoHeads.lean`, `Survival.lean` |
| `[G,S]` is normal in `G` and `S`-stable, and `[G,S] = ⟨M(G), M(G)^ρ⟩ = [[G,S],S]` (cited from GZ09 §3 Lemma 2) | `commS_normal`, `commS_subgroupOf_normal` (with `commS_le_self`), `commS_stable`; `commS_eq_closure_pair`, `commS_eq_closure_transl3`, and `commS_le` (any subgroup containing `ρ` and `M(G)` contains `[G,S]`); `commS_commS` | `CoreTransfer.lean`, `Generation.lean` |
| The other facts stated in §2: `P_G(V)` is the largest `G`-submodule in `V⁺`; a `3`-group acting on a nonzero module of characteristic three fixes a nonzero vector; translations of an `S`-quotient lift; `(vg)s = (vs)g^s`; admissibility passes to combined submodules, quotient modules, `S`-stable acting subgroups and the faithful acting image | `posCore_greatest`, `posCoreAddSubgroup`; `exists_fixed_of_threeGroup` (finite modules); `map_tr`; `act_rc_act`; `admissible_sub`, `admissible_quot`, `admissible_mono`, `admissible_descend` | `CoreTransfer.lean`, `SimpleMark.lean`, `Module.lean`, `FirstLayer.lean`, `TwoHeads.lean`, `Survival.lean`, `Section.lean` |
| Lemma 2.1 (quadratic identity), complete | `quadratic` (main assertion); `quadratic_conj` (every `S`-conjugate `m^s`, and also that `u(m^s-1)` is fixed by `ρ` and `σ`), via `act_rc_sub` and `conj_of_fixed` | `Quadratic.lean` |
| Lemma 2.2 (abelian normal sections), complete | `section_admissible` (first assertion); `section_admissible_descend` (every quotient through which the action factors, via `RightRep.descend` and `admissible_descend`; more generally `admissible_comap_iff`, `admissible_of_comap_eq`); `section_admissible_quot`, `section_admissible_quot_descend` (normal sections `A₁/A₀`) | `Section.lean` |
| Section 3, preamble (`vm = v` for `m ∈ M(G)` of order prime to three, and for its `S`-conjugates) | `act_eq_self_of_coprime_conj`, `act_eq_self_of_coprime` | `Quadratic.lean` |
| Lemma 3.1 (label support), complete, including the last sentence on extending scalars | `label_support` (any right `𝔾`-set of labels, any module, any `v` with `v + vm + vm² = 0` for `m ∈ M(G)`); `label_support_of_admissible` (the draft's setting, via `quadratic_sum`); `label_support_baseChange` (after extending scalars to `K ⊗ V`, with `RightRep.baseChange`) | `LabelSupport.lean` |
| Lemma 3.2 (coprime normal subgroups), complete | `coprime_normal` (both assertions); `commS_fix_of_coprime` (`[A,S]` fixes `v`); `isSemisimpleModule_opRing` (Maschke's theorem for `A`); `exists_fixed_mem`, `twist_eq_of_fixed` (the types occurring in `v` are `S`-fixed); `commutator_le_of_commS_le`, `commutator_fix_of_commS_fix` (the last step, without quotients); `sSupIndep.le_sSup_diff` (`v` lies in the sum of the components where it has a nonzero part) | `Coprime.lean` |
| Lemma 3.3 (the layer acts trivially), from the moving triality classification | `components_act_trivially`, `componentAlternative_of_models`, `simpleModuloCenter_componentOrbit` | `ComponentQ0.lean`, `ComponentOrbit.lean`, `TrialityGeneration.lean` |
| Theorem 3.4, including its faithful formulation and unconditional solvable case | `faithfulQ0_iff_q0`, `zeroCore_of_solvable`, `q0_of_movingTrialityModels` | `FaithfulQ0.lean`, `ZeroCore.lean`, `ClassifiedQ0.lean` |
| Lemma 4.1 (simple marked modules), **assuming Theorem 3.4** as the hypothesis `Q0` | `simplemark` | `SimpleMark.lean` |
| Lemma 4.2 (sign twisting), complete | `dphi_zero` (linear-algebra core), `doublesign_core`, `doublesign` | `DoubleSign.lean` |
| Lemma 4.3 (two augmentation quotients), **assuming Theorem 3.4** as the hypothesis `Q0`; also the map `b(g) = v(g-1) + WI_G` that Theorem 4.6 uses | `twoheads` (both assertions), `twoheads_core`, `bmap_add`, `bmap_span` | `TwoHeads.lean` |
| Lemma 4.4 (three frames), complete | `exists_threePower_transl` (first assertion), `threeframes` (second assertion) | `ThreeFrames.lean`, `ThreeFramesCore.lean` |
| Lemma 4.5 (core transfer), complete | `coretransfer` (`P_K(X) = P_M(X)` and `[K,S] = K`), `commS_commS` | `CoreTransfer.lean` |
| Theorem 4.6 (survival of fixed vectors), **assuming Theorem 3.4** as the hypothesis `Q0` | `survival`; `survival_cyclic` (for a cyclic submodule `vkG` of any admissible `V`); `survival_step` (the induction step); `survival_sub` (the induction hypothesis for cyclic submodules) | `Survival.lean` |
| Theorem 4.7 (kernels and triality orbits of ordinary constituents), **assuming Theorem 3.4** as the hypothesis `Q0` | `firstlayer_kernel` (kernel assertion, for any simple `kG`-subquotient `SimpleSQ`); `firstlayer_kernel_nogen` (the same, with no hypothesis on the ambient group); `firstlayer_orbit` (orbit, pointwise-fixing and multiplicity assertions for a combined-simple subquotient on which `G` acts nontrivially, as `OrbitThree`, which also states `U₀ + U₀ρ + U₀ρ² = U`, a direct sum since distinct isotypic components are independent); `orbit_three` (the orbit argument for one combined-simple module, given `E(U) = 0` and the kernel assertion for its simple submodules; also used in the proof of Theorem 1.1, by `terminal_simple`); `SimpleSQ.pass` (the Jordan–Hölder step) | `FirstLayer.lean` |
| Clifford theory: twisting simple submodules and isotypic components by the normalizer (Lemmas 3.2, 4.4 and 6.2, Theorem 4.7, the proof of Theorem 1.1, and the semisimplicity of combined-simple modules in Section 6), fixed vectors of `3`-power operators (Lemmas 4.4 and 6.2, Theorems 4.6 and 4.7, the proof of Theorem 1.1) | `twist_isotypic`, `isSimpleModule_twist`, `exists_fixed_of_pow` | `Clifford.lean` |
| Lemma 6.1 (coordinate model), complete | `coord_mem_iff`, `coord_commutator`, `coord_two` | `Coordinates.lean` |
| Section 6, the common kernel `Γ₀` of the ordinary constituents of `X`, complete: it is normalized by `G` and `S`; its elements act unipotently, so it is a `3`-group when `G` acts faithfully on `X`; then it acts trivially on every constituent of every finite module of characteristic three | `constKer` (over all simple `kG`-subquotients), `constKer_normal`, `constKer_subgroupOf_normal` (`Γ₀` is normal in `G`), `constKer_conj_ρ`, `constKer_conj_σ`, `constKer_unipotent`, `constKer_threeGroup`; `kerSQ_of_normal_threeGroup`, `constKer_kerSQ` (modules for the ambient group), `constKer_kerSQ_rep` (modules for `G` alone) | `Constituents.lean` |
| Section 6, the passage to the coordinate model, **assuming Theorem 3.4** as the hypothesis `Q0` (through Theorem 4.7): `J = Γ/Γ₀` embeds equivariantly in `K³`, its image satisfies the hypotheses of Lemma 6.1, and every constituent of `X` has support of size at most one | `coordinate_model`; `coordMap` (into `(G/N₀)³`), `coordMap_isCoordMap`, `CoordMap.coordModel`, `coordMap_ker` (the kernel is `Γ₀`), `coordMapRangeEquiv` and `coordMapRangeEquiv_mk` (`J ≅ G/Γ₀`), `sigmaKer_eq_top` and `coordMap_range_eq_bot` (`J = K = 1` when all factors are trivial), `support_le_one`, `coordMap_ker_kerSQ` and `coordMap_ker_kerSQ_rep` (if `G` acts faithfully on `X`, the kernel acts trivially on the constituents of every finite module of characteristic three, for the ambient group or for `G` alone); `exists_combined_container`, `simpleSQ_imgSQ`, `simpleSQ_preSQ`, `isSemisimpleModule_of_combinedSimple`, `exists_simple_of_simpleSQ` (constituents inside `𝔾`-simple subquotients, combined-simple by `hgen`). Only the kernel and support statements use `Q0`: `orbit_coords`, `coordMap_eq_one_iff`, `coordMap_ker`, `coordMapRangeEquiv`, `coordMapRangeEquiv_mk`, `coordMap_ker_kerSQ`, `coordMap_ker_kerSQ_rep`, `support_le_one` and `coordinate_model` | `Passage.lean`, `Constituents.lean` |
| Lemma 6.2, **assuming Theorem 3.4** as the hypothesis `Q0` | `two_support` (every finite admissible module of characteristic three, every equivariant coordinate map `CoordMap`); `two_support_nogen` (no hypothesis on the ambient group); `two_support_simple` (the argument inside one module with `E(U) = 0`, without `Q0`); `two_support_core` (the key step: `(a,1)` and `(1,a)` act alike ⇒ both copies of `K'` act trivially) | `TwoSupport.lean`, `Coordinates.lean` |
| Section 6, the induction on degrees, **assuming Theorem 3.4** as the hypothesis `Q0` (through Lemma 6.2 and the passage): every constituent in every degree has support of size at most one | `support_degrees` (layers `Λ i`, the draft's `Λ_{i+1}`, with `G`-equivariant biadditive maps `Λ i × X → Λ (i + 1)` whose values generate); `support_step` (the induction step); `exists_kerSQ_of_bilinGen` (for every constituent `Z` of `T` there are constituents `W` of `A` and `Y` of `B` such that whatever acts trivially on `W` and on `Y` acts trivially on `Z`; no exactness is used), `act_sub_mem_prodSpan` (the factor `(A₂/A₁) ⊗ (B₂/B₁)`), `support_subset_union`, `card_support_le_two`; `DTriv.ker`, `ker_of_card_support_le_two` (a support of size at most two makes `ker Φ` act trivially); `constKer_kerSQ_degrees` (so `Γ₀` acts trivially on every constituent in every degree, without faithfulness); `BilinGen`, `prodSpan`, `RightRep.tensor`, `bilinGen_tmul`, `bilinGen_of_tensor` (`A ⊗ B` and its equivariant quotients). Only `support_step`, `support_degrees` and `constKer_kerSQ_degrees` use `Q0` | `Degrees.lean` |
| The proof of Theorem 1.1 (the last lower-central factor), **assuming Theorem 3.4** (`Q0`) **and the conclusions of Proposition 5.2** (`Tower`, which the next row builds from the inputs from the loop) | `finiteDoro_of_tower` (Theorem 1.1 from `Q0` and `h52`); `tower_false` (given `Q0`, no `Tower` exists for a finite `G` with triality and `G ≤ [G, S]`, in an ambient group generated by `G`, `ρ` and `σ`); `terminal_minimal` (a nonzero minimal combined submodule `V` of the last layer), `terminal_simple` (`E(V) = 0`, the orbit argument and `P_G(V) = 0`); `fixOn_of_support` (the single type: a simple `kG`-submodule with `S`-invariant kernel and support of size at most two is acted on trivially), via `commute_of_dTriv` (`H` is abelian by `J' = D₀D₁D₂`), `fixOn_of_commute` (Schur's lemma, little Wedderburn, power maps), `isCyclic_of_divisionRing` and `eq_one_of_pow_three`. Of these, `isCyclic_of_divisionRing`, `eq_one_of_pow_three`, `commute_of_dTriv`, `fixOn_of_commute` and `fixOn_of_support` do not use `Q0` | `LastFactor.lean` |
| Proposition 5.2, group-theoretic part, **given the inputs from the loop** (the hypotheses of `LoopInputs.tower`, which are `hloop` without `G ≤ [G, S]`: a finite `G` with triality in an ambient group generated by `G`, `ρ` and `σ`, and `t` with the properties `LoopInputs`): `N = ⟨t^G⟩` is normal and `S`-stable; its lower central layers are finite admissible modules of characteristic three; `X` is generated by the `G`-conjugates of `v = tN'`, with `vρ = v` and `vσ = -v`; the commutator induces equivariant surjections `Λ_{i-1} ⊗ X ↠ Λ_i`; `d` is the class of `N`; and `(Λ_d)^G = 0` and `P_G(Λ_d) = 0` | `LoopInputs.tower` (the `Tower`; its data by `LoopInputs.tower_Λ`, `LoopInputs.tower_R`, `LoopInputs.tower_v`, `LoopInputs.tower_f`, `LoopInputs.tower_d`), `LoopInputs.nonempty_tower`; `normalClosureIn`, `rc_mem_normalClosureIn`, `normalClosureIn_normal`, `LoopInputs.normal`; `layerSub`, `Layer`, `mkL`, `layerRep`, `layerRep_mkL`, `layerRep_admissible` (Lemma 2.2), `finite_layer`; `commL`, `commL_mul_left`, `commL_mul_right`, `commL_eq_zero_left`, `commL_eq_zero_right` (the case `s = 2` of `[γ_r(N), γ_s(N)] ≤ γ_{r+s}(N)`), `commL_congr_left`, `commL_congr_right`, `layerComm`, `layerComm_mkL`, `bilinGen_layerComm`; `BilinGen.lift`, `BilinGen.lift_surjective`, `BilinGen.lift_equivariant`, `char3_of_closure`, `BilinGen.char3`; `closure_layerRep_mkL`, `char3_layer_zero`, `char3_layer`, `LoopInputs.pow_three_eq_one` (`t³ = 1` from triality and `isPGroup`); `LoopInputs.isNilpotent`, `LoopInputs.towerIndex`, `LoopInputs.lcs_towerIndex_succ_eq_bot`, `LoopInputs.lcs_towerIndex_ne_bot`, `LoopInputs.nilpotencyClass_eq`; `mkL_injective_of_eq_bot` (`Λ_d = γ_d(N)`), `exists_layer_ne_zero_of_ne_bot`, `LoopInputs.last_layer`. With `G ≤ [G, S]`: `loopInputs_false` and `finiteDoro_of_loopInputs`, the only two that use `Q0` | `LowerCentral.lean` |
| Prop. 5.2, last paragraph, first loop step (`f` commuting with all `L_y, R_y` is `x ↦ bx = xb`, `b` left nuclear); used by `commuting_map_mem_center` and `eq_id_of_commutes_center` in `LoopAlgebra.lean` (instantiated in `Containment.lean`) | `commuting_map_is_translation` | `Statement.lean` |
| §1, §5 preamble, and Prop. 5.2, loop algebra (no `Q0`): Moufang inverse properties; coincidence of the three nuclei (proved from `x⁻¹(xy) = y` and `(xy)y⁻¹ = x` alone in any magma); `L_x`, `R_x`, `Mlt(L)`, `Inn(L)` and transitivity; reflection `j : x ↦ x⁻¹` (`j L_x j = R_x⁻¹`, `j R_x j = L_x⁻¹`, `jpermAut`, generator uniqueness); centralizer of `Mlt(L)` in `Sym(L)` (`V^Γ = 0`, behind `LoopInputs.center`); odd-orbit block argument (`V⁺` fixes `1` and triviality of `j`-centralized normalized subgroups, behind `LoopInputs.fixed_σ`); parametric transfer along injective `φ : mlt L →* 𝔾` | `leftNucleus`, `middleNucleus`, `rightNucleus`, `mul_inv_cancel_left_of_ip`, `inv_mul_cancel_right_of_ip`, `inv_inv_of_ip`, `inv_mul_rev_of_ip`, `inv_mem_leftNucleus_of_ip`, `inv_mem_rightNucleus_of_ip`, `leftNucleus_subset_middleNucleus_of_ip`, `leftNucleus_subset_rightNucleus_of_ip`, `middleNucleus_subset_leftNucleus_of_ip`, `rightNucleus_subset_leftNucleus_of_ip`; `MoufangLoop.flexible`, `MoufangLoop.moufang_mirror`, `loopInv`, `mul_loopInv`, `loopInv_mul`, `mul_loopInv_cancel_left`, `loopInv_mul_cancel_left`, `loopInv_mul_cancel_right`, `mul_loopInv_cancel_right`, `loopInv_eq_of_mul_eq_one_left`, `loopInv_mul_rev`; `mem_nucleus_of_left`, `mem_nucleus_of_middle`, `mem_nucleus_of_right`, `leftNucleus_eq_nucleus`, `middleNucleus_eq_nucleus`, `rightNucleus_eq_nucleus`, `loopInv_mem_nucleus`; `Lperm`, `Rperm`, `Lperm_eq_one_iff`, `mlt`, `inn`, `mem_inn_iff`, `mlt_isPretransitive`, `Lperm_eq_Rperm_iff`; `center_eq_singleton_of_nucleus`, `commuting_right_is_leftTranslation`, `commuting_left_is_rightTranslation`, `commuting_map_mem_all_nuclei`, `commuting_map_mem_center`, `eq_id_of_commutes_center`, `eq_id_of_commutes_right`, `eq_id_of_commutes_left`, `eq_id_of_commutes`, `centralizer_range_Rperm_eq_bot`, `centralizer_range_Lperm_eq_bot`, `centralizer_mlt_eq_bot_of_center`, `centralizer_mlt_eq_bot`, `eq_one_of_rc_mlt_eq_self_of_center`, `eq_one_of_rc_mlt_eq_self`, `center_mlt_eq_bot_of_center`, `center_mlt_eq_bot`, `center_of_embed`, `center_of_embed_of_nucleus`; `Lperm_inv`, `Rperm_inv`, `Lperm_mul_self_of_loopInv_eq`, `jperm`, `jperm_Lperm_jperm`, `jperm_Rperm_jperm`, `jperm_Lperm_jperm_inv`, `jperm_Rperm_jperm_inv`, `rc_Lperm_jperm`, `rc_Rperm_jperm`, `rc_Lperm_jperm_of_mem_commutant`, `rc_jperm_mem_mlt`, `jpermAut`, `jpermAut_mul_self`, `rc_eq_jperm_of_gens`; `rc_eq_self_iff`, `eq_bot_of_fix_of_transitive`, `isBlock_orbit_of_norm`, `odd_card_orbit_of_odd_card`, `odd_card_orbit_of_isPGroup`, `eq_bot_of_fix_one`, `eq_bot_of_fix_one_of_Lperm`, `apply_one_eq_one_of_rc_jperm_of_Lperm`, `apply_one_eq_one_of_rc_jperm`, `eq_bot_of_le_odd_card_orbit_of_rc_jperm`, `eq_bot_of_odd_card_orbit_of_rc_jperm`, `eq_bot_of_odd_card_orbit_of_Lperm_of_rc_jperm`, `eq_bot_of_odd_card_of_rc_jperm`, `eq_bot_of_isPGroup_of_rc_jperm`, `eq_bot_of_isPGroup_three_of_rc_jperm`, `eq_bot_of_le_isPGroup_of_rc_jperm`, `fixed_σ_of_embed` | `LoopAlgebra.lean` |
| Prop. 5.2, Glauberman's canonical triality on `Mlt(L)`, `G = [G, S]`, `c³ ∈ Z(L)` / `c³ = 1`, and ambient group `Mlt(L) ⋊ S₃` (no `Q0`): generic `S₃` split extension `N ⋊ S₃`; middle translations `M_x = L_x R_x = R_x L_x`; `Autotopism L` and `thirdProj L` (`ker ≅ middleNucleus L`); autotopism triality `autoRho`/`autoSigma`, left/right Moufang laws, and full `TriId` without `Nuc(L) = 1`; unconditional `(L_c)³ = L_{c³}` and `c³ ∈ C(L) ∩ Nuc(L)` (hence `c³ = 1` under `Z(L) = 1` or `Nuc(L) = 1`, without Phillips 2016 in Prop. 5.2); `mltAuto L` with `IsTriality` and `mltAuto L = [mltAuto L, S]` without `Nuc(L) = 1`; under `Nuc(L) = 1`, `mltAutoEquiv`, `canonRho` (`L_x^ρ = R_x`, `R_x^ρ = M_x⁻¹`, generator uniqueness, `S₃` relations, `TriId`), ambient `Mlt(L) ⋊ S₃` (`canon_isTriality`, `canon_le_commS`, `canon_commS_eq`, `canon_closure_eq_top`, `canonG_finite`, `canonAmbient_finite`, `t^ρ = t`, `t^σ = t⁻¹`, `t³ = 1`, `L_x⁻¹ L_x^σ = M_x⁻¹` and its `ρ`/`ρ²`-translates, `canon_center`, `canon_fixed_σ`) | `s3PermFrame`, `s3Perm_mem_S3elts`, `S3Frame.toPermHom`, `S3Frame.ofRightAut`, `S3Ext`, `s3ExtFrame`, `s3ExtBase`, `s3Ext_finite`, `s3Ext_rc_inr`, `s3Ext_rc_ρ`, `s3Ext_rc_σ`, `s3Ext_ofRightAut_rc_ρ`, `s3Ext_ofRightAut_rc_σ`, `s3Ext_closure_eq_top`, `s3Ext_isTriality_of_triId`; `Mperm`, `Mperm_one`, `Mperm_mem_mlt`, `mlt_hom_ext`, `Mperm_apply'`, `Mperm_eq_Rperm_mul_Lperm`, `Lperm_mul_Rperm_comm`, `Mperm_inv`, `rc_Mperm_jperm`; `Autotopism`, `thirdProj`, `autotopism_third_eq_one_spec`, `thirdProj_injective_of_middleNucleus`, `thirdProj_injective_iff_middleNucleus`, `autoRho`, `autoSigma`, `thirdProj_injective`, `thirdProj_injective_iff`, `autoRho_cube`, `autoSigma_sq`, `autoSigma_mul_autoRho_sq`, `autoM`, `autoL`, `autoR`, `MoufangLoop.moufang_left`, `MoufangLoop.moufang_right`, `autoL_mul_autoR`, `autoR_mul_autoL`, `autoRho_autoL`, `autoRho_autoR`, `autoRho_autoM_inv`, `autoSigma_autoL`, `autoSigma_autoR`, `autoSigma_autoM`, `autoSigma_eq_self_of_apply_one`, `exists_autoSigma_fixed_mul_autoL`, `auto_triId`, `auto_isTriality`; `Mperm_eq_Lperm_sq_of_mem_commutant`, `Lperm_pow_three_eq_Lperm_cube_and_mem_center`, `Lperm_pow_three_eq_Lperm_cube`, `cube_mem_center_of_mem_commutant`, `cube_mem_nucleus_of_mem_commutant`, `cube_eq_one_of_center`, `cube_left_eq_one_of_center`, `Lperm_pow_three_of_center`, `Mperm_eq_Lperm_inv_of_center`, `Lperm_pow_three_of_mem_commutant`, `cube_eq_one_of_mem_commutant`, `cube_left_eq_one_of_mem_commutant`, `Mperm_eq_Lperm_inv_of_mem_commutant`; `mltAuto`, `autoRho_mem_mltAuto`, `autoSigma_mem_mltAuto`, `map_thirdProj_mltAuto`, `mltAutoRho`, `mltAutoSigma`, `mltAutoRho_cube`, `mltAutoSigma_sq`, `mltAutoSigma_mul_mltAutoRho_sq`, `mltAuto_triId`, `mltAuto_isTriality`, `mltAuto_le_commS`, `mltAuto_commS_eq`; `mltAutoEquiv`, `canonRho`, `jpermAut_Lperm_of_mem_commutant`, `mltAutoEquiv_mltAutoSigma`, `mltAutoEquiv_mltAutoRho`, `canonRho_Lperm`, `canonRho_Rperm`, `canonRho_Mperm_inv`, `canonRho_Mperm`, `eq_canonRho_of_gens`, `rc_eq_canonRho_of_gens`, `canonRho_cube`, `jpermAut_mul_canonRho_sq`, `canonRho_mul_jpermAut_sq`, `canon_triId_aut`, `canonRho_Lperm_of_mem_commutant`; `canonAmbient`, `canonFrame`, `canonInl`, `canonG`, `canonInl_injective`, `canonInl_range`, `canonInl_mem_canonG`, `mem_canonG_iff`, `canonInl_eq_one_iff`, `canonInl_Lperm_ne_one`, `canonG_finite`, `canonAmbient_finite`, `canon_rc_ρ`, `canon_rc_σ`, `canon_rc_Lperm_ρ`, `canon_rc_Rperm_ρ`, `canon_rc_Mperm_inv_ρ`, `canon_rc_Mperm_ρ`, `canon_rc_Lperm_σ`, `canon_rc_Rperm_σ`, `canon_rc_Mperm_σ`, `canon_rc_Lperm_ρ_of_mem_commutant`, `canon_rc_Lperm_σ_of_mem_commutant`, `canonInl_Lperm_pow_three_of_mem_commutant`, `canon_tr_Lperm_σ`, `canon_tr_Lperm_σ_rc_ρ`, `canon_tr_Lperm_σ_rc_ρ_sq`, `canon_isTriality`, `canon_le_commS`, `canon_commS_eq`, `canon_closure_eq_top`, `canon_center`, `canon_fixed_σ` | `CanonicalTriality.lean` |
| Lemma 5.1 | `threeLoopAssociator_mem_center`, `loopAssociator_cube_of_commutant`, `isPGroup_threeMlt`, `card_threeGenerated`, `isPGroup_normalClosure_mltLeft` | `AssociatorCentrality.lean`, `Containment.lean` |
| Doro’s nonsimple reduction and graph-to-Paige identification | `TrialityFactors.simple_or_coordinate`, `D4.graphTriality_paige`, `D4.graphTranslation_equiv` | `DoroNonsimple.lean`, `D4GraphIdentification.lean` |
| Theorem 3.4 and Theorem 1.1 from ordinary simple-group recognition | `q0_of_hallLiebeckRecognition`, `finiteDoro_of_hallLiebeckRecognition` | `HallRecognition.lean`, `LiebeckRecognition.lean` |
| Outer generators and moved involution class | `rotation_outer`, `cube_of_isConj`, `exists_moved_involution` | `OuterTriality.lean`, `DiagonalTriality.lean`, `InvolutionTranslation.lean` |
| Orthogonal involutions and the pinned graph coset | `extend_isometry`, `wallSpinor`, `oddFormClassification`, `graph_classes_exactly_two` | `D4OrthogonalGeneration.lean`, `D4WallStep.lean`, `D4OddForms.lean`, `D4GraphClasses.lean` |
| Ordinary simple-group data to recognition, Q0 and finite Doro | `liebeckRecognition_of_cfsg`, `hallLiebeckRecognition_of_cfsg`, `q0_of_cfsg`, `finiteDoro_of_cfsg` | `FiniteDoroCFSG.lean` |
| Theorems 3.4 and 1.1 without classification hypotheses | `Doro.Imported.q0_of_full_cfsg`, `Doro.Imported.finiteDoro_of_full_cfsg` | [Full.lean](cfsg/scripts/Full.lean), [fresh import](cfsg/scripts/CheckFull.lean) |

### Conventions

* Right conjugation `x^y = y⁻¹xy` is `rc x y`. Right actions are used throughout, as in the paper.
* A group with triality is a subgroup `G` of an ambient group `𝔾` with elements `ρ, σ`
  satisfying the `S₃` relations (`S3Frame`). `S` acts by conjugation (`IsTriality`).
  Every group with triality embeds this way in `G ⋊ S`.
* *Admissible* (`Admissible`) is the paper's definition taken literally. The split
  extension `V ⋊ G`, inside `V ⋊ 𝔾`, satisfies the triality identity.
* Characteristic three is the hypothesis `Char3 V : ∀ x, x + x + x = 0`.
* `S = ⟨ρ, σ⟩` is `Subgroup.closure {ρ, σ}`, which is the set `S3elts F` of the six words
  `1, ρ, ρ², σ, ρσ, ρ²σ` (`coe_closure_eq_S3elts`). The words need not be distinct, since `S`
  may act with a kernel.
* In Lemma 2.2, a quotient of `B` through which an action factors is the image of `B` in
  `𝔾/K`, for a normal subgroup `K` that acts trivially (`RightRep.descend`). A normal section
  `A₁/A₀` is realized as the image of `A₁` in `𝔾/A₀` (`secRep`): `A₀` is normal in the
  ambient group, `A₁ ≤ B` is normalized by the ambient group, and the image is abelian.
* For Lemma 4.2, admissibility of `U ⊗ k₋` is taken in criterion form (`OpNormNeg`: the
  norm equation with `σ` replaced by `-σ`). By `admissible_iff_opNorm`, this is equivalent to
  admissibility of the twisted module wherever that module is defined.
* `P_H(X)` is `posCore R σ H`, the set of `x` with `xh ∈ X⁺` for all `h ∈ H`. `[G,S]` is
  `commS F G`. `E_r(X) = 0` is stated directly: no nonzero `x` has `xr = x` and `xσ = -x`.
* In Lemma 4.4, `k = 𝔽₃`. The character `χ` is a function `𝔾 → ZMod 3`, additive on `G`,
  and `M` is given as its kernel in `G`. The module `X` is a finite abelian group of
  exponent three with a right action. Clifford theory uses Mathlib's isotypic components
  over the ring `opRing R M` generated by the operators of `M`. These components are
  independent in any module, so no semisimple socle has to be formed in Lemma 4.4. (Section 6
  uses semisimplicity: `isSemisimpleModule_of_combinedSimple`.)
* In Lemma 4.3, `W = VI_G` is `augSub R G ⊤`, the subgroup generated by the `x(g-1)`, and
  `WI_G` is `augSub R G W`. The ambient group is assumed to be generated by `G`, `ρ` and `σ`,
  as `G ⋊ S` is (hypothesis `hgen`). Then combined submodules are `𝔾`-submodules, and
  subquotients (`RightRep.sub`, `RightRep.quot`) are again modules for `𝔾`.
* Theorem 4.6 is proved by strong induction on `|V|` (`SurvivalAt n`, over all ambient
  groups, frames and groups with triality in `Type`). The induction statement keeps the
  hypothesis that `𝔾` is generated by `G` and `S`, so that Lemma 4.3 applies. The smaller
  counterexamples of the paper are cyclic submodules `ukH` of the same `V`. `survival_sub`
  restricts the ambient group to `⟨H, ρ, σ⟩` (`S3Frame.restrict`, `RightRep.comap`), where
  `ukH` is a submodule, and applies the induction hypothesis there. The final theorem
  `survival` has no hypothesis on the ambient group.
* In Theorem 4.7 and Section 6, an ordinary simple constituent is a simple `kG`-subquotient `Z₂/Z₁`
  (`SimpleSQ`; every composition factor is one), and its kernel is the set of `g ∈ G` with
  `y(g-1) ∈ Z₁` for all `y ∈ Z₂` (`KerSQ`). For Theorem 4.7, the ambient group is generated
  by `G`, `ρ` and `σ` (`hgen`), as for Lemma 4.3. The orbit assertions are stated with Mathlib's
  `isotypicComponents` over `opRing R G` (`OrbitThree`): the components are exactly
  `U₀, U₀ρ, U₀ρ²`, they are distinct and sum to the module, `σ` stabilizes `U₀` and fixes it
  pointwise (`ρσ` and `ρ²σ` fix `U₀ρ` and `U₀ρ²` pointwise), and all three are simple. The
  least counterexample of the kernel argument is replaced by a combined submodule `Y` of the
  same module, maximal among those with an offending constituent above it.
  `firstlayer_kernel_nogen` removes the hypothesis `hgen` from the kernel assertion by
  restricting the ambient group to `⟨G, ρ, σ⟩`, as is done for Theorem 4.6.
* In Section 6, `Γ₀` is `constKer R G`, the common kernel of the actions on all simple
  `kG`-subquotients of `X`. Each of them is isomorphic to a composition factor, so this is the
  draft's `Γ₀`. An equivariant coordinate map (`CoordMap`) is a homomorphism `Φ : G → K³`
  with `Φ(γ^ρ) = (x₂, x₀, x₁)` and `Φ(γ^σ) = (x₀, x₂, x₁)` for `Φ(γ) = (x₀, x₁, x₂)`, and
  with coordinate `0` onto `K`. The draft's `K` is the image of `Γ` on `Y₀`, the direct sum
  of the `σ`-fixed summands `U₀` of the combined factors with nontrivial ordinary action. The
  formalization takes `K = G/N₀` instead, where `N₀` (`sigmaKer`) is the common kernel of the
  constituents of `X` on which `σ` acts trivially. The support of a constituent is defined
  through preimages: `i` is in the support unless every `γ ∈ G` with `Φ(γ) ∈ D_i` acts
  trivially (`DTriv`, `support`). This needs no hypothesis that the action factors through
  `J`. When `ker Φ` acts trivially, this is the draft's support; otherwise it is
  `{0, 1, 2}`. The passage to the coordinate model and `two_support` keep the hypothesis
  `hgen` of Theorem 4.7; `two_support_nogen` removes it. At the end of Section 6,
  `support_degrees`, `terminal_minimal` and `tower_false` keep `hgen` (`h52`, or `hloop`,
  supplies it), as does the corollary `constKer_kerSQ_degrees`, and `support_step`,
  `fixOn_of_support` and `terminal_simple` do not need it. In Proposition 5.2,
  `rc_mem_normalClosureIn`, `normalClosureIn_normal`, `LoopInputs.normal`, `LoopInputs.tower`
  (with `tower_Λ`, …, `tower_d`) and `LoopInputs.nonempty_tower` use `hgen` only for the
  normality of `N` in the ambient group. `loopInputs_false` uses it for that and passes it to
  `tower_false`, and `finiteDoro_of_loopInputs` takes it from `hloop`.
* In the induction on degrees, a tensor product enters only through a biadditive map
  `μ : A × B → T`, equivariant for `G`, whose values generate `T` (`BilinGen`). This is the
  form in which the proof of Proposition 5.2 first produces its maps ("The group commutator
  induces biadditive maps `Λ_{i-1} × X → Λ_i` whose values generate `Λ_i`"). `A ⊗ B`
  (`RightRep.tensor`, over `ℤ`, which for groups of exponent three is `⊗` over `𝔽₃`) and each
  of its `G`-equivariant quotients give such a map (`bilinGen_tmul`, `bilinGen_of_tensor`).
  Conversely, such a map induces an equivariant surjection `A ⊗ B ↠ T` (`BilinGen.lift`). The
  images of `A' ⊗ B'` in `T` are the subgroups `prodSpan μ A' B'`. The layers are indexed
  from `0`: `Λ i` is the draft's `Λ_{i+1}`, so `Λ 0 = X`.
* The conclusions of Proposition 5.2 and of its proof that Section 6 uses form the structure
  `Tower F G`, for a group `G` with triality (the draft's `Γ`, or `G` itself): finite
  layers `Λ i` of characteristic three, each a representation of the ambient group admissible
  for `G`; `v ∈ Λ 0` with `vρ = v`, `vσ = -v` and `Λ 0 = vkG`; `G`-equivariant surjections
  `Λ i ⊗ Λ 0 ↠ Λ (i + 1)`; a nonzero layer `Λ d`; and, for every nonzero minimal combined
  submodule `V` of `Λ d`, `V^G = 0` and no nonzero `G`-submodule of `V` fixed pointwise by `σ`
  (that is, `P_G(V) = 0`, by `posCore_greatest`). Here `d` is Lean's index: "`Λ d` (the
  draft's `Λ_{d+1}`) is nonzero" replaces "`d + 1` is the class of `N`". The draft also has
  `v ≠ 0` (which follows from the fields: otherwise every layer is zero), equivariance under
  `S`, `Λ (d + 1) = 0` (the draft's `Λ_{d+2} = 0`) and the faithfulness of `Γ` on `X`; none of
  these is assumed. The hypothesis `h52` of `finiteDoro_of_tower` says that every finite
  Moufang loop with trivial nucleus and nontrivial commutant gives a `Tower`, for a finite `G`
  with triality and `G ≤ [G, S]`, in an ambient group generated by `G`, `ρ` and `σ` (the
  draft's `Γ ⋊ S`, or `G ⋊ S`). Since `FiniteDoro` makes `h52` hold vacuously, the content of
  this conditional proof is `tower_false` (given `Q0`, no `Tower` exists under these
  conditions), together with `h52` (in particular each field of `Tower`) following from
  Proposition 5.2 and its proof.
* The group-theoretic part of Proposition 5.2 is proved from what its proof takes from the
  loop. `N = ⟨t^G⟩` is `normalClosureIn G t`, the subgroup generated by the `t^g`, `g ∈ G`.
  `N.lowerCentralSeries i` (Mathlib, computed in the ambient group) is the draft's
  `γ_{i+1}(N)`, and `Layer N i` (the draft's `Λ_{i+1}`) is the image of `γ_{i+1}(N)` in
  `𝔾/γ_{i+2}(N)`, with the conjugation action `layerRep` (the `secRep` of Lemma 2.2, pulled
  back to `𝔾`). Mathlib's commutator is `⁅x, y⁆ = x y x⁻¹ y⁻¹`. The paper's
  `[x, y] = x⁻¹ y⁻¹ x y` is `⁅x⁻¹, y⁻¹⁆`, which gives the same subgroups and, by
  biadditivity, the same maps on the layers. `Γ = G/C_G(X)` is not formed: the `Tower` is
  built for `G` itself (`LoopInputs.tower`), with `d` the class of `N` minus one. What the
  proof takes from the loop is the hypothesis `hloop` of `finiteDoro_of_loopInputs`: a finite
  group `G` with triality (the multiplication group with Glauberman's canonical triality),
  `G ≤ [G, S]`, an ambient group generated by `G`, `ρ` and `σ` (the draft's `G ⋊ S`), and an
  element `t` (the draft's `L_c = R_c`) with the properties `LoopInputs`: `t ∈ G`, `t ≠ 1`,
  `t^ρ = t`, `t^σ = t⁻¹`; `N` is a `3`-group (Lemma 5.1, which assumes `c³ = 1`); no
  nontrivial element of `N` is central in `G` (`center`, from the draft's argument for
  `V^Γ = 0`); and no nontrivial subgroup of `N` normalized by `G` is centralized by `σ`
  (`fixed_σ`, from the draft's argument for `V⁺`, run with the block `N(1)` or directly with
  `W(1)`). The standalone loop algebra behind both `center` and `fixed_σ` is now proved in
  `LoopAlgebra.lean` (including trivial centralizer in all of `Equiv.Perm L`,
  `centralizer_mlt_eq_bot`, the block `W(1)` form `eq_bot_of_le_isPGroup_of_rc_jperm`, the
  draft's block `V(1)` form `eq_bot_of_le_odd_card_orbit_of_rc_jperm`, and parametric transfer
  lemmas `center_of_embed`, `center_of_embed_of_nucleus` and `fixed_σ_of_embed`), and
  `CanonicalTriality.lean` constructs Glauberman's canonical triality on `mlt L`, `G = [G, S]`,
  `c³ = 1`, and the ambient group `canonAmbient` (`mlt L ⋊ S₃`, with `canon_center` and
  `canon_fixed_σ`). The final argument in `Containment.lean` supplies every field of
  `LoopInputs`, including its 3-group field by Lemma 5.1.
  `fixed_σ` is what the argument for `V⁺` proves; the argument for `V^Γ = 0` proves
  `C_{Sym(L)}(Mlt(L)) = 1` (hence `Z(G) = 1`), of which `center` keeps the part the proof
  uses. Proposition 5.2 states less, only for the simple
  combined submodules of the last layer. `t³ = 1` is not a separate input: it follows from
  triality and the `3`-group property (`LoopInputs.pow_three_eq_one`); the draft's `c³ = 1`
  is still needed, as the hypothesis of Lemma 5.1. `hloop` implies
  `h52` without `Q0` (by `LoopInputs.tower`), so as a proposition it is the stronger
  hypothesis. What `finiteDoro_of_loopInputs` gains over `finiteDoro_of_tower` is that the
  group theory of Proposition 5.2 is checked rather than assumed. Since `FiniteDoro` makes
  `hloop` hold vacuously, the content of this conditional proof is `loopInputs_false`,
  together with `hloop` following from the draft's §5.
* In the loop algebra (`LoopAlgebra.lean`), `Equiv.Perm L` composes functions with the
  rightmost permutation applied first (`(f * g) x = f (g x)`), matching §5 of the draft.
  `Lperm a` (`x ↦ a * x`), `Rperm a` (`x ↦ x * a`), `mlt L = ⟨L_x, R_x⟩` and
  `inn L = MulAction.stabilizer (mlt L) 1` are defined for any `Loop L`, with faithfulness
  built into `mlt L ≤ Equiv.Perm L`. No global `Inv L` instance is registered on
  `MoufangLoop L`; instead `loopInv` is a plain `noncomputable def` picking the right inverse
  via `Function.surjInv (Loop.left_bij x).2 1`, parameterized by `[MoufangLoop L]` so it
  always denotes a two-sided inverse. `leftNucleus`, `middleNucleus` and `rightNucleus` take
  `[Mul L]`, while `commutant` and `nucleus` (`Statement.lean`) keep `[MoufangLoop L]`; the
  loop center `Z(L)` is written inline as `commutant L ∩ nucleus L`. Conjugation by the
  inversion permutation `jperm : x ↦ loopInv x` uses `rc · jperm` (and is bundled as
  `jpermAut L : MulAut (mlt L)`). In the odd-orbit lemmas, `Odd (Nat.card β)` automatically
  forces `Finite β`, since Mathlib sets `Nat.card β = 0` for infinite types. All declarations
  in `LoopAlgebra.lean` are universe-polymorphic (`Type*`).
* In the canonical triality construction (`CanonicalTriality.lean`), `s3PermFrame` gives the
  concrete `S₃` frame on `Equiv.Perm (Fin 3)` (`ρ = (0 1 2)`, `σ = (1 2)`), and every
  `F : S3Frame ℍ` extends to `F.toPermHom : Equiv.Perm (Fin 3) →* ℍ`. Because Mathlib's
  `SemidirectProduct` satisfies `rc (inl x) (inr s) = inl ((φ s)⁻¹ x)`, `S3Frame.ofRightAut`
  turns right-action automorphisms `(ρ, σ)` satisfying `ρ³ = σ² = (σρ)² = 1` into the
  left-action frame `(ρ⁻¹, σ)` so that right conjugation in `S3Ext F := N ⋊ S₃` applies `ρ`
  and `σ`. `Mperm x := Lperm x * Rperm x` is defined for `[Loop L]`, `Autotopism L` and
  `thirdProj L` for `[Mul L]`, and `mltAuto L := ⟨autoL x, autoR x⟩ ≤ Autotopism L` for
  `[MoufangLoop L]`. Under `hN : nucleus L = {1}`, `mltAutoEquiv L hN : mltAuto L ≃* mlt L`
  transports `mltAutoRho L` to `canonRho L hN` via `MulAut.congr` and intertwines
  `mltAutoSigma L` with `jpermAut L` definitionally (`mltAutoEquiv_mltAutoSigma`).
  `canonAmbient L hN` (`abbrev` for `S3Ext`), `canonInl L hN` (`abbrev` for
  `SemidirectProduct.inl`), `canonFrame L hN`, and `canonG L hN` realize `Mlt(L) ⋊ S₃` without
  registering any global instances (`s3Ext_finite` and `canonAmbient_finite` are plain
  theorems). All declarations except concrete `s3PermFrame` and `s3Perm_mem_S3elts` on
  `Equiv.Perm (Fin 3)` are universe-polymorphic (`Type*`).
* In Lemma 3.1, a right `G ⋊ S`-set is a `RightSet 𝔾 Ω`: a set with a right action of the
  ambient group. The subspaces `F_ω` are additive subgroups `L ω` of the module, and
  `F_ω h = F_{ω^h}` is weakened to `L ω h ⊆ L (ω^h)` for `h ∈ G`. "Fixed by `S`" means
  fixed by `ρ` and `σ`. Extending scalars is `RightRep.baseChange`, the module
  `K ⊗_{𝔽₃} V` for a commutative `𝔽₃`-algebra `K`. For this `V` is an `𝔽₃`-module
  (`Module (ZMod 3) V`), not just a group with `Char3 V`.
* In Lemma 3.2, "order prime to three" is `¬ 3 ∣ Nat.card A`, which also makes `A` finite.
  `[A,G]` is Mathlib's `⁅A, G⁆`, generated by the `a g a⁻¹ g⁻¹`. These are the paper's
  `[a⁻¹, g⁻¹]`, so the subgroup is the same. The restriction of `V` to `A` is decomposed
  over `𝔽₃`, into Mathlib's isotypic components over `opRing R A`. Maschke's theorem makes
  this module semisimple (`isSemisimpleModule_opRing`). The normalizer `nrm A` permutes the
  components (`twistSet`), and Lemma 3.1 is applied with `nrm A` as the ambient group
  (`S3Frame.restrict`). So `coprime_normal` has no hypothesis on the ambient group.
* `Q0` is the kernel form of Theorem 3.4. `faithfulQ0_iff_q0` proves the equivalence
  with the faithful zero-core formulation and `q0_of_movingTrialityModels` discharges
  the module theorem from the specified classification input. These endpoints use
  groups and modules in `Type`; several of their auxiliary lemmas are universe-polymorphic.
* The tactic `s3_simp F` normalizes words in `ρ, σ` and free letters. It is a complete
  rewriting system for the free product of a free group with `S₃`. Many identities in the
  paper are formal consequences of the `S₃` relations, and this tactic checks them.

## Verification scope

The standalone package and the default CFSG build provide the intermediate
implications. The [full proof](cfsg/scripts/Full.lean) uses the two upstream
theorems. See [the verification record](cfsg/README.md#end-to-end-verification)
for commands, cache provenance and the scope of the separate kernel checks.

## What the formalization found

The formalized steps hold as the draft states them, through the end of the proof of
Theorem 1.1; in Section 6 one construction (`Y₀`) has to be made precise. In a few places the
formal proof needs less than the draft uses:

* **Proposition 5.2, canonical triality (`CanonicalTriality.lean`).** Glauberman's canonical
  triality on `Mlt(L)`, the full triality identity, `G = [G, S]`, `c³ ∈ Nuc(L)` and `c³ = 1`,
  and the ambient split extension `Mlt(L) ⋊ S₃` check from the Moufang identity alone, with no
  citations (replacing Proposition 5.2's citations of Grishkov–Zavarnitsine and
  Drápal–Vojtěchovský at lines 702–705 and of Phillips 2016 at lines 695–697). The formal proof
  writes out the compressed steps explicitly: constructing `S₃` and `N ⋊ S₃` with the left/right
  action sign flip (`S3Frame.ofRightAut`); middle translations `M_x = L_x R_x = R_x L_x` via
  flexibility; extending `ρ` and `σ` to `Autotopism L` via `autoRho` and `autoSigma` and
  verifying the `S₃` relations; deriving `autoL`, `autoR`, and the left/right Moufang laws from
  `autoM` and `autoRho`; proving full `TriId` on all of `Autotopism L` by showing every autotopism
  with `γ 1 = 1` is fixed by `autoSigma` (`autoSigma_eq_self_of_apply_one`) and factoring any
  `h = p * autoL b` (`exists_autoSigma_fixed_mul_autoL`) so `h⁻¹ h^σ = (autoM b)⁻¹`;
  restricting to `mltAuto L`, mapping onto `mlt L` via `thirdProj L`, characterizing
  `ker (thirdProj L)` via `autotopism_third_eq_one_spec`, and invoking
  `middleNucleus_eq_nucleus` for `thirdProj_injective`; establishing generator uniqueness
  (`mlt_hom_ext`, `eq_canonRho_of_gens`, `rc_eq_canonRho_of_gens`); and proving `canon_le_commS`
  directly via `L_x = R_x⁻¹ R_x^{ρσ}` and `R_x = L_x⁻¹ L_x^{ρ²σ}` (avoiding `commS_stable`,
  while `canon_tr_Lperm_σ`, `canon_tr_Lperm_σ_rc_ρ`, and `canon_tr_Lperm_σ_rc_ρ_sq` separately
  record the draft's `L_x⁻¹ L_x^σ = M_x⁻¹` and its `ρ`/`ρ²`-translates).

  It needs less in four places (all checked non-circular):
  * **Full triality on `Autotopism L` and `mltAuto L`, and `G = [G, S]` on `mltAuto L`, need no
    `Nuc(L) = 1`.** Both `Autotopism L` (`auto_triId`, `auto_isTriality`) and `mltAuto L`
    (`mltAuto_triId`, `mltAuto_isTriality`) satisfy the full triality identity for every Moufang
    loop, without `Nuc(L) = 1` and without finiteness, and `mltAuto L` also satisfies
    `mltAuto L = [mltAuto L, S]` (`mltAuto_le_commS`, `mltAuto_commS_eq`; whereas
    `[Autotopism L, S] = mltAuto L < Autotopism L` in general). Even under `Nuc(L) = 1`,
    `canonRho`, `canon_isTriality`, `canon_commS_eq`, and `canon_closure_eq_top` need no
    finiteness (only `canonG_finite`, `canonAmbient_finite`, and `canon_fixed_σ` do).
  * **`c³ ∈ C(L) ∩ Nuc(L)` and `c³ = 1` without Phillips 2016 in Proposition 5.2.** For any
    Moufang loop (no `Nuc(L) = 1`) and `c ∈ C(L)`, `(autoL c)⁻¹ * autoR c ∈ ker (thirdProj L)`
    directly gives `(L_c)³ = L_{c³}` (`Lperm_pow_three_eq_Lperm_cube`) and
    `c³ ∈ C(L) ∩ Nuc(L)` (`cube_mem_center_of_mem_commutant`,
    `cube_mem_nucleus_of_mem_commutant`). Thus `c³ = 1`, `(L_c)³ = 1`, and `M_c = L_c⁻¹` hold
    under trivial center `C(L) ∩ Nuc(L) = 1` alone (`cube_eq_one_of_center`,
    `cube_left_eq_one_of_center`, `Lperm_pow_three_of_center`, `Mperm_eq_Lperm_inv_of_center`—
    strictly weaker than `Nuc(L) = 1`, witnessed by `S₃`, where `canonRho` fails to exist).
    This removes Phillips 2016 from Proposition 5.2's proof (lines 695–697); Phillips 2016
    Theorem 2.2(2a)–(2b) is still cited inside Lemma 5.1 (lines 637 and 657).
  * **`thirdProj` kernel characterization vs. coincidence of nuclei.** In any `Loop L`,
    `Function.Injective (thirdProj L) ↔ middleNucleus L = {1}`
    (`thirdProj_injective_iff_middleNucleus`) needs no inverse properties or Moufang identity.
    In a `MoufangLoop L`, passing from `nucleus L = {1}` to `middleNucleus L = {1}` in
    `thirdProj_injective` and `thirdProj_injective_iff` genuinely uses
    `middleNucleus L ⊆ nucleus L` (`middleNucleus_eq_nucleus`, unlike two-sided `V^Γ = 0` in
    `LoopAlgebra.lean`). On the restriction of `thirdProj L` to `mltAuto L` (all `mltAutoEquiv`
    needs), `nucleus L = {1}` is sufficient, not necessary: the restriction is already
    injective on `Multiplicative (ZMod 3)` and on `M(S₃, 2) × C₃`, while failing on `C₂` and
    `S₃`.
  * **Weaker loop hypotheses for helper pieces.** `Mperm`, `Mperm_apply`, `Mperm_one`,
    `Mperm_mem_mlt`, and `mlt_hom_ext` (for any `[Monoid ℍ]`) need only `[Loop L]`; `autoRho`,
    `autoSigma`, their `S₃` relations, `rc_Mperm_jperm`, and `autoSigma_eq_self_of_apply_one`
    mathematically need only inverse properties (`[MoufangLoop L]` is kept to match
    `loopInv`/`jperm`).
* **Proposition 5.2, loop algebra (`LoopAlgebra.lean`).** The arguments for the reflection
  `j`, `V⁺`, and `V^Γ = 0` check, as does the §1 claim that the three nuclei of a Moufang loop
  coincide. The formal proof writes out the compressed loop-theoretic steps explicitly:
  deriving flexibility, the mirror middle Moufang law `(xy)(zx) = x((yz)x)`, two-sided
  inverses, left/right inverse properties, and `(xy)⁻¹ = y⁻¹x⁻¹` from `(xy)(zx) = (x(yz))x`;
  proving coincidence of the three nuclei; verifying `L_x⁻¹ = L_{x⁻¹}`, `R_x⁻¹ = R_{x⁻¹}`,
  `j L_x j = R_x⁻¹`, `j R_x j = L_x⁻¹`, and `j`-stability of `Mlt(L)`; showing `1⁻¹ = 1` gives
  `f(1)⁻¹ = f(1)` from `fj = jf`; showing `L_x` is a fixed-point-free involution for
  `x = x⁻¹ ≠ 1` stabilizing `V(1)` (`mapsTo_orbit_of_norm`, bypassing `isBlock_orbit_of_norm`),
  contradicting odd `|V(1)|` via `Equiv.Perm.card_fixedPoints_modEq`; and verifying
  transitivity of `Mlt(L)` and triviality of a normalized subgroup fixing `1`. Three minor
  omissions in the draft's prose were noted: lines 733–734 write "elementary abelian" without
  repeating `3`-group (oddness of `|B|` comes from `V ≤ Λ_d` being a finite `3`-group); and
  in the first paragraph of Proposition 5.2's proof (now formalized in `CanonicalTriality.lean`),
  `M_y = L_y R_y` is defined only locally inside Lemma 5.1's proof (line 647) before `M_x⁻¹`
  at lines 699 and 708 (where line 708 also uses flexibility `L_x R_x = R_x L_x` implicitly),
  and lines 697–705 do not note that `Nuc(L) = 1` is used for well-definedness of `ρ` in
  general (sufficient, though not strictly necessary: `ρ` fails on e.g. `C₂` and `S₃`, while
  `ρ = id` works on `C₃`; whereas `σ` via `j` is well-defined for every Moufang loop).

  It needs less in five places (none circular):
  * **Inverse properties alone give AAIP and nucleus coincidence.** In any magma `[Mul L]`
    with `inv : L → L` satisfying just `hl : ∀ x y, inv x * (x * y) = y` and
    `hr : ∀ x y, (x * y) * inv y = x` (no identity element and no Moufang identity), the
    companion laws `x * (inv x * y) = y` and `(x * inv y) * y = x` follow from `hl` and `hr`
    individually (`mul_inv_cancel_left_of_ip`, `inv_mul_cancel_right_of_ip`), `inv` is
    automatically an involution (`inv_inv_of_ip`), `(xy)⁻¹ = y⁻¹x⁻¹` holds
    (`inv_mul_rev_of_ip`), and `leftNucleus L`, `middleNucleus L` and `rightNucleus L` all
    coincide (`*_subset_*_of_ip`). (Note that if any nucleus is nonempty under `hl` and `hr`,
    the magma automatically acquires a unique two-sided identity, so identity-less
    single-`inv` IP quasigroups have empty nuclei, while non-Moufang IP loops witness
    nontrivial proper coinciding nuclei.)
  * **Two-sided `V^Γ = 0` needs no nucleus coincidence at all.** In any `Loop L` (in fact any
    unital magma), a map `f : L → L` commuting with *both* all `L_y` and all `R_y` sends `1`
    into all three nuclei directly (`commuting_map_mem_all_nuclei`:
    `(x b) y = f(x) y = f(xy) = x f(y) = x (b y)` for middle associativity). In
    `commuting_map_mem_center` this eliminates both `mem_nucleus_of_left` and
    `Classical.choice`. Coincidence of nuclei is cited nowhere else in the draft; it IS
    genuinely needed for the one-sided sharpenings below, and in `CanonicalTriality.lean` to
    deduce `middleNucleus L = {1}` from `nucleus L = {1}` in `thirdProj_injective` and
    `thirdProj_injective_iff`. (For `c³ ∈ nucleus L`, `Lperm_pow_three_eq_Lperm_cube_and_mem_center`
    currently invokes `mem_nucleus_of_middle` for convenience, though all three nuclear laws for
    `c³` also follow directly from `autoL c * autoM c` and `autoM c * autoR c` without
    coincidence of nuclei.)
  * **Stronger centralizer conclusions and weaker hypotheses.** Given both `L_y` and `R_y`,
    trivial center `C(L) ∩ Nuc(L) = 1` suffices (`eq_id_of_commutes_center`,
    `centralizer_mlt_eq_bot_of_center`, `eq_one_of_rc_mlt_eq_self_of_center`,
    `center_mlt_eq_bot_of_center`). Given `Nuc(L) = 1`, commuting with right translations
    `R_y` alone—or left translations `L_y` alone—already suffices (`eq_id_of_commutes_right`,
    `eq_id_of_commutes_left`, `centralizer_range_Rperm_eq_bot`,
    `centralizer_range_Lperm_eq_bot`). The permutation centralizer vanishes in all of
    `Equiv.Perm L`, not only in `Mlt(L)`, and without finiteness (`f` need not even be a
    permutation). (Transferring into an ambient group `𝔾` via `center_of_embed` does use
    `x ∈ φ.range`, supplied by `t ∈ G`.)
  * **Weaker hypotheses on `V` and `W` in the block argument.** Neither `V` nor `W` need be
    abelian, elementary abelian, `ρ`-stable, or simple, and `Nuc(L) = 1` is unused. Inside
    `Equiv.Perm L`, neither need lie in `mlt L` (in `fixed_σ_of_embed`, `W ≤ N ≤ φ.range`
    pulls every element of `W` back into `mlt L`, where `σ` acts as `jperm`). `V` needs no
    `jperm`-stability at all; `W` is centralized by `jperm`, so it is automatically fixed by
    the reflection. Any odd `Nat.card (MulAction.orbit V 1)` (automatically finite, no
    `[Finite L]`) or any `IsPGroup p W` for odd `p` (not necessarily prime) with finite orbit
    `W(1)` suffices (`odd_card_orbit_of_isPGroup`, `eq_bot_of_isPGroup_of_rc_jperm`).
  * **Block `W(1)` directly, and left translations only.** For `LoopInputs.fixed_σ`,
    `eq_bot_of_le_isPGroup_of_rc_jperm` uses the block `W(1)` directly (so `N` need not be
    normalized by `mlt L`), whereas the stronger claim "every element of `V⁺` fixes `1`"
    genuinely needs an ambient normalized subgroup `V` (`apply_one_eq_one_of_rc_jperm`;
    `eq_bot_of_le_odd_card_orbit_of_rc_jperm` keeps `hnormV` only to mirror the draft's direct
    block-`V(1)` proof, whereas for `W = ⊥` alone `hnormW` plus transitivity of `mlt L`
    already gives `|W(1)| ∣ |V(1)|`). In
    `apply_one_eq_one_of_rc_jperm_of_Lperm`, only normalization of `V` by `L_{f(1)}` is used;
    in `eq_bot_of_fix_one_of_Lperm` and `eq_bot_of_odd_card_orbit_of_Lperm_of_rc_jperm`, only
    right-conjugation invariance under the left translations `L_y` is used.
* **Proposition 5.2, group-theoretic part.** The argument checks, given what it takes from the
  loop. The formal proof writes out three compressed steps:
  * "… the usual commutator identities make the errors in additivity lie in `γ_{i+1}(N)`,
    using `[γ_r(N), γ_s(N)] ≤ γ_{r+s}(N)`". Additivity, and well-definedness in the first
    variable, need only the definition `[γ_r(N), N] = γ_{r+1}(N)` (`commL_mul_left`,
    `commL_mul_right`, `commL_congr_left`). The draft asserts ("induces"), but does not
    argue, that the bracket is well defined on the layers. Well-definedness in `X` is the one
    step that uses the cited inclusion, and only its case `s = 2`,
    `[γ_r(N), N'] ≤ γ_{r+2}(N)`. This needs no three-subgroup lemma:
    `y ↦ [x, y]γ_{r+2}(N)` is a homomorphism from `N` to an abelian group, so it kills `N'`
    (`commL_eq_zero_right`).
  * "As `t^ρ = t` and `t^σ = t⁻¹`, the normal closure `N` is `S`-stable" also uses that `G` is
    `S`-stable: `(t^g)^s = (t^s)^{g^s}` with `g^s ∈ G` (`rc_mem_normalClosureIn`). This is
    automatic in the draft, where `S` acts on `G`; here it is a hypothesis, as `G` is a
    subgroup of the ambient group.
  * "Finally `Λ_d = γ_d(N)`": the class `d` exists because the finite `3`-group `N` is
    nilpotent, and `γ_{d+1}(N) = 1` makes the quotient map injective on `γ_d(N)`
    (`mkL_injective_of_eq_bot`). A `G`-submodule of `Λ_d` then pulls back to a subgroup of
    `γ_d(N)` normalized by `G` (in `LoopInputs.last_layer`).

  It needs less in five places:
  * `Γ = G/C_G(X)` is not needed, nor the faithfulness of `Γ` on `X`. `G` acts on the layers
    directly, Lemma 2.2 gives admissibility for `G`, and `tower_false` needs no faithfulness,
    so the `Tower` is built for `G`. So "Any element killing the action on `X` acts trivially
    on every `Λ_i` …", "The quotient `Γ` inherits triality and `Γ = [Γ,S]`" and "Quotienting
    the acting group by the common kernel on `X` gives admissibility for `Γ` in every degree"
    are not needed. They are correct. The last two use that `C_G(X)` is `S`-stable (as `X` is
    a module for `G ⋊ S`), and the last also that it contains `N` (which acts trivially on
    `N/N'`), so that `Γ` is a quotient of `G/γ_{i+1}(N)`; the draft leaves both implicit.
  * `v ≠ 0` is not needed, nor the equivariance of the surjections under `S` (it holds:
    `bilinGen_layerComm` is equivariant for the whole ambient group).
  * `t³ = 1` is not needed as a separate input: it follows from the triality identity, since
    `t⁻¹t^σ = t⁻²` is fixed by `ρ`, and from `N` being a `3`-group
    (`LoopInputs.pow_three_eq_one`). The draft uses `c³ = 1` twice: as the hypothesis of
    Lemma 5.1, which gives the `3`-group property, and for `3X = 0`. Only the first use
    remains, so `c³ = 1` is still needed. It can come from Phillips, as in the draft, or from
    autotopisms / canonical triality (`CanonicalTriality.lean`:
    `Lperm_pow_three_eq_Lperm_cube`, `cube_mem_center_of_mem_commutant`,
    `Lperm_pow_three_of_mem_commutant`, `cube_eq_one_of_mem_commutant`; under `Nuc(L) = 1`,
    `t = t^ρ = R_c^ρ = M_c⁻¹ = t⁻²` also directly gives `t³ = 1`). Phillips 2016 is cited
    inside Lemma 5.1 as well (lines 637 and 657).
  * "Elementary abelian" enters only as characteristic three. "Simple" and the minimality of
    `V` are not needed: the arguments for `V^Γ = 0` and for `V⁺` give `(Λ_d)^G = 0` and
    `P_G(Λ_d) = 0` for the whole last layer (`LoopInputs.last_layer`).
  * In the group theory, the `3`-group property of `N` is used only for nilpotency and for
    `t³ = 1`; the draft also uses it for `v ≠ 0`. The draft's argument for `V⁺` uses the
    block `V(1)`, of odd size as `V` is an elementary abelian `3`-group. It works, with the
    block `N(1)` (of odd size as `N` is a `3`-group), for every subgroup of `N` normalized by
    `G` (and `LoopAlgebra.lean`'s `eq_bot_of_le_isPGroup_of_rc_jperm` runs directly with the
    block `W(1)`, without needing `N` normalized by `mlt L`). The argument for `V^Γ = 0` shows
    that `G` has trivial centralizer in `Sym(L)` (hence trivial center), and only the elements
    of `N` are needed.
* **Section 6, `Γ₀` and the coordinate model.** The argument checks. One object is left
  unclear, one step is compressed, and the Jordan–Hölder theorem is used implicitly:
  * The draft's `Y₀` is "the direct sum of the summands `U₀`" over the factors of a combined
    composition series. These summands lie in different factors, so `Y₀ρ`, `Y₀ρ²`,
    `Y₀ ⊕ Y₁ ⊕ Y₂` and the transport `y ↦ yρ^i` make sense only in the direct sum of the
    factors, which the draft does not introduce, and the draft's `α₀` depends on the series.
    The formal proof never uses the draft's `α₀` (the action on `Y₀`): it takes `K = G/N₀`,
    where `N₀` is the common kernel of the constituents of `X` on which `σ` acts trivially.
    For comparison, `N₀` lies in the kernel of the draft's `α₀`, because every `U₀` is such a
    constituent, so the draft's `K` is a quotient of `G/N₀`. (Jordan–Hölder and the kernel
    and orbit assertions of Theorem 4.7 give equality, so the two choices of `K` are
    isomorphic; this is not formalized, and not needed.)
  * "The kernel of `Γ` on `Y₀ ⊕ Y₁ ⊕ Y₂` is `Γ₀`, because the remaining factors have trivial
    ordinary action": in the formal proof, one inclusion uses that every constituent of `X`
    lies, up to its kernel, inside a combined-simple factor (`exists_combined_container`,
    combined-simple by `hgen` through `subquot_simple`), and that a nontrivial factor is
    `U₀ + U₀ρ + U₀ρ²` (Theorem 4.7). The other uses `Γ₀ ≤ N₀` and
    the `ρ`-stability of `Γ₀`.
  * The draft uses the Jordan–Hölder theorem implicitly in four places: for the `S`-stability
    of `Γ₀`, for the factors of `X` being those of the combined factors, for "all ordinary
    constituents of `X`", and for "a combined-simple subquotient `U` containing its type" in
    Lemma 6.2. The formal proof never uses the theorem itself (uniqueness of composition
    factors up to isomorphism). It uses only its passing step `SimpleSQ.pass`, through
    `exists_combined_container`, which transfers kernels, not isomorphism types. `Γ₀` is
    defined over all simple subquotients. That suffices, since supports depend only on
    kernels.

  It needs less in three places:
  * Supports are defined through preimages in `G` of the `D_i`. So the faithfulness of `Γ` on
    `X`, the block unitriangular embedding and "`Γ₀` acts trivially on every such module" are
    used by none of `coordinate_model`, `support_le_one` and `two_support`, nor by the
    induction on degrees and the proof of Theorem 1.1 (below). They serve only to
    identify the formal support with the draft's support through `J` for constituents of
    other modules (`coordMap_ker_kerSQ` for the ambient group, `coordMap_ker_kerSQ_rep` for
    `G` alone; the identification itself is argued in the `Passage.lean` docstrings, not
    stated in Lean). On constituents of `X`, `Γ₀` acts trivially by definition, and on those
    of the layers `Λ_i` the induction on degrees gives this without faithfulness
    (`constKer_kerSQ_degrees`).
  * The block unitriangular matrices become `(p - 1)^n = 0`, hence `p^{3^n} = 1`, on `X`
    (`constKer_unipotent`). Of the `S`-stability of `Γ₀`, only `ρ`-stability is used.
  * Of Theorem 4.7 the passage uses only that the components are `U₀, U₀ρ, U₀ρ²` and sum to
    the factor, that `U₀` is simple, and that `σ` fixes it pointwise. The case "all ordinary
    factors are trivial" needs no special treatment (`sigmaKer_eq_top`).
* **Lemma 6.2.** The proof checks. The formal proof writes out four compressed steps:
  * Twisting by `ρ` shifts supports by `+1`, twisting by `σ` negates them
    (`dTriv_twist_ρ`, `dTriv_twist_σ`), and an isotypic component has the support of its type
    (`fix_isotypic`). The draft uses these rules without stating them.
  * The vectors in the size-six and size-three arguments are nonzero because distinct
    isotypic components are independent (`no_disjoint_ρ`, and `C'` is disjoint from
    `C'ρ + C'ρ²`).
  * "Its representation factors through `J/D₀ = K × K`" needs `D₀` to act trivially on the
    component, and the projection to coordinates `1, 2` to have the preimage of `D₀` as its
    kernel (Lemma 6.1, `coord_two`). With supports defined through preimages, `Γ₀` need not
    act trivially for this.
  * The ordinary socle of `U` is semisimple by definition. What the proof needs is that it is
    all of `U`, by combined simplicity, as in the draft's proof of Theorem 4.7
    (`isSemisimpleModule_of_combinedSimple`).

  It needs less in three places:
  * The argument inside one module (`two_support_simple`) needs only a simple submodule,
    `E(U) = 0`, characteristic three, `G = [G, S]` (for Lemma 6.1), and that `ρ` and `σ`
    normalize `G`. It needs no finiteness, no combined simplicity and no semisimplicity. In
    `two_support`, combined simplicity gives `E(U) = 0` (Lemma 4.1) and the semisimplicity
    of `U`, which serves only to replace the constituent by a simple submodule with the same
    kernel.
  * "Its isotypic components form a single `S`-orbit", "the orbit of types has size three or
    six" and "in size three there is exactly one isotypic component of support `{1,2}`" are
    not needed. Supports tell `C'` and `C'σ` apart from `C'ρ` and `C'ρ²`. If `C'σ ≠ C'`, the
    two `ρ`-orbits are disjoint and the draft's size-six argument applies. This covers both
    of the draft's cases.
  * The ambient group need not be generated by `G`, `ρ` and `σ` (`two_support_nogen`).
* **Section 6, the induction on degrees.** The argument checks. The formal proof writes out one
  compressed step: "By Proposition 5.2, `Λ_i` is an admissible quotient of this tensor
  product. Lemma 6.2 excludes size two in `Λ_i`." Lemma 6.2 applies to `Λ_i`, not to the
  factors `W ⊗ Y`, which are not admissible (they are not even modules for `S`). So the
  argument also needs that every constituent of a quotient of `Λ_{i-1} ⊗ X` comes from a
  constituent of some factor `W ⊗ Y`, which is the Jordan–Hölder theorem on top of exactness.
  The formal proof works in `Λ_i` directly, with the images of the `A' ⊗ B'` (`prodSpan`), and
  transfers only kernels (`exists_kerSQ_of_bilinGen`): whatever acts trivially on `W` and on
  `Y` acts trivially on the constituent.

  It needs less in three places:
  * No exactness of `⊗`, no fixed composition series of `Λ_{i-1}` and `X`, and no isomorphism
    types. Of the Jordan–Hölder theorem only its passing step `SimpleSQ.pass` is used.
  * No tensor product: a `G`-equivariant biadditive map whose values generate (`BilinGen`)
    suffices, and the proof of Proposition 5.2 builds exactly such maps before passing to
    tensor products (`bilinGen_layerComm`). Equivariance of these maps under `S` is not used:
    `S` enters through the layers, which are admissible modules for the ambient group, and
    through `v ∈ E(X)`.
  * The faithfulness of `Γ` on `X` is not needed. A support of size at most two already makes
    `ker Φ` act trivially, since `ker Φ` lies in the preimage of every `D_i`
    (`ker_of_card_support_le_two`). So the induction itself shows that `Γ₀` acts trivially on
    every constituent in every degree (`constKer_kerSQ_degrees`, with `coordMap_ker`). The
    draft's argument that `Γ₀` is a normal `3`-group, which uses faithfulness, is not needed
    for Theorem 1.1.
* **Section 6, the proof of Theorem 1.1.** The argument checks, given Theorem 3.4 and
  Proposition 5.2 (or, through `LoopInputs.tower`, given Theorem 3.4 and what Proposition 5.2
  takes from the loop). The formal proof writes out three compressed steps:
  * "Its support is `S`-invariant" needs the rule that twisting by `ρ` shifts supports by `+1`
    (`dTriv_twist_ρ`), which the draft does not state.
  * "The kernel on `W` is `S`-stable because its type is invariant" and "Semisimplicity yields
    `V^Γ = V`": in the formal proof both follow from the single isotypic component being all
    of `V`, by combined simplicity (`orbit_three`, the step excluding `Cρ = C`). An element
    fixing a simple submodule `N` pointwise then fixes `V` pointwise (`fix_isotypic`), so the
    kernel on `N` is the kernel on `V`, which is `S`-stable.
  * "A `ρ`-fixed vector on one `ρ`-orbit minus its `σ`-image would lie in `E(V)`" omits that
    the vector is nonzero, and why the difference is nonzero: distinct isotypic components are
    independent (`sSupIndep_isotypicComponents`, used with `no_disjoint_ρ`). The proof of
    Theorem 4.7 says that both are nonzero, though not why the difference is.

  It needs less in four places:
  * Semisimplicity is not assumed, and the orbit analysis does not need it. In the
    single-type case the proof shows directly, by combined simplicity, that `V` is one
    isotypic component; this is the semisimplicity that "Semisimplicity yields `V^Γ = V`"
    uses. "One `S`-orbit of types" is not used.
  * Of the `S`-invariance of the support only `ρ`-invariance is used, and a support of size at
    most two, not only one, is already empty: a nonempty subset of the coordinates invariant
    under `i ↦ i - 1` has three elements. So in the last degree the union bound could replace
    Lemma 6.2 (`terminal_minimal` assumes only supports of size at most two).
  * "`H` inherits triality and `H = [H,S]`" is not used as stated: the triality identity and
    `G ≤ [G,S] = ⟨M(G) ∪ M(G)^ρ ∪ M(G)^{ρ²}⟩` are used in `G` itself
    (`commS_eq_closure_transl3`), and `H` is never formed as a group with triality.
  * The faithfulness of `Γ` on `X` is not used. "The ordinary image `H` on `W` is abelian by
    `J' = D₀D₁D₂`" needs the action on `W` to factor through `J`. The draft gets this from
    `Γ₀` acting trivially on every simple module, which uses faithfulness; the formal proof
    gets it from the empty support (`DTriv.ker`). Of the last layer only `Λ_d ≠ 0` is used,
    not that `d` is the class of `N` (that is, not `Λ_{d+1} = 0`). The proof of
    Proposition 5.2 uses the class, to identify `Λ_d` with `γ_d(N)`.

  Three steps are used in an equivalent form:
  * Of "cyclic of order prime to three" the order is used, as in the draft, only in an
    elementwise form: in a division ring of characteristic three, `x³ = 1` forces `x = 1`,
    since `(x - 1)³ = x³ - 1` (`eq_one_of_pow_three`). Cyclicity comes from the operators
    lying in `End(W)`, a finite field by Schur's lemma and little Wedderburn
    (`fixOn_of_commute`, `isCyclic_of_divisionRing`).
  * "As `Aut(H)` is abelian" is used for two automorphisms: `ρ` and `σ` act on the cyclic
    group `H = G/ker π` (`π` the action on `W`) by power maps, which commute, so `σρσ = ρ²`
    makes `ρ` act trivially.
  * `V^Γ = 0` is used only to make `Γ` act nontrivially on `V` (for `E(V) = 0`, and to exclude
    the single type); for combined-simple `V` the two are equivalent, since `V^Γ` is a
    combined submodule. `P_Γ(V) = 0` is used only for the simple component `U₀` fixed
    pointwise by `σ`.
* **Lemma 3.1.** The proof checks. The formal proof needs less in three places:
  * Of the subspaces it uses only `F_ω h ⊆ F_{ω^h}` for `h ∈ G`, and of `v` only
    `v + vm + vm² = 0` for `m ∈ M(G)`. It needs no finiteness, cyclicity, `v ≠ 0` or
    characteristic hypothesis on the module, and the labels can be any right `𝔾`-set.
  * It does not form `H = ⟨m, m^ρ, m^{ρ²}⟩` or the cosets of `H_ω`. The argument unwinds into
    statements about `ω^m` and `ω^{m⁻¹}` and uses only `m^σ = m⁻¹` and `m m^ρ m^{ρ²} = 1`.
    It needs neither that `H` is abelian nor that `m` and `m^ρ` commute.
  * The last sentence, on extending scalars, holds because the identity `v + vm + vm² = 0` is
    linear in `v` (`label_support_baseChange`). The draft uses this sentence only in
    Lemma 3.2, and the formal proof of Lemma 3.2 does not need it.
* **Lemma 3.2.** The proof checks. The formal proof writes out three compressed steps:
  * "Since `S` acts trivially on `A/[A,S]`, every type occurring in `v` is `S`-fixed": for
    `s ∈ {ρ, σ}` and a simple `A`-submodule `U` fixed pointwise by `[A,S]`, the map `x ↦ xs`
    is an isomorphism of `A`-modules `U → Us`, since `ms = j·sm` with `j ∈ [A,S]`.
  * "Conjugation by `g` and by `g^s` thus induces the same automorphism of the subgroup":
    for a subgroup `B` normalized by `G` and containing `[A,S]` (in the formal proof, the
    kernel of the action on `V`), the `g ∈ G` that act trivially on `A` modulo `B` form a
    subgroup containing every `g⁻¹g^s`.
  * "`vG` … stays in the sum of the isotypic spaces already occurring in `v`": `v` lies in
    that sum by a lemma on independent families in a modular lattice
    (`sSupIndep.le_sSup_diff`).

  It needs less in three places:
  * No extension of scalars to `𝔽̄₃`. The isotypic components over `𝔽₃` (over `opRing R A`)
    serve as the labels, and Maschke's theorem is proved by averaging.
  * No quotients `G/B_ω`. Once `[A,S]` acts trivially on `V`, the draft's argument, applied
    once to the kernel of the action on `V`, shows that `[A,G]` acts trivially
    (`commutator_fix_of_commS_fix`). So the `[A,G]` clause follows from the `[A,S]` clause,
    the standing hypotheses on `G` (`S`-stable, `G = [G,S]`) and the hypotheses of Lemma 3.2
    on `A` (normal in `G`, `S`-stable), with no coprimality, finiteness, admissibility or
    cyclicity. The argument works for any subgroup `B` normalized by `G` and containing
    `[A,S]`, which need not be `S`-stable or inside `A`. With `A` fixed pointwise by `S` and
    `B = 1`, `commutator_le_of_commS_le` is also the step of Lemma 3.3 "a normal subgroup
    fixed pointwise by `S` centralizes `[G,S]=G`".
  * `G` need not be finite (only `V` is), and `v ≠ 0` is not needed. Lemma 3.1 is applied
    with the normalizer of `A` as the ambient group, so there is no hypothesis on the
    ambient group.
* **Lemma 4.5.** `M(K) = M(M)` and `[M,S] = ⟨M(M) ∪ M(M)^ρ ∪ M(M)^{ρ²}⟩ = ⟨M(M), M(M)^ρ⟩`
  follow from the definitions and the triality identity. The step "by normality of `K` in
  `M`" is not needed: `C = P_K(X)` is shown to be `M`-stable directly.
* **Lemma 4.4, first assertion.** The `ρ`-invariance of `χ` is not used. The power is
  `m^{r²}`, where `r` is the prime-to-three part of the order of `m`.
* **Lemma 4.4, second assertion.** The proof follows the draft's Clifford argument. In the
  case `B = A`, it does not show that `H₀ = ⟨g, ρ⟩` acts as a `3`-group. It finds the common
  fixed vector in three steps: a vector of `Y` fixed by `[g, ρ]`, then by `g`, then by `ρ`.
  Only `X` is assumed finite, not `G`, and `χ` need not be assumed onto.
* **Lemma 4.3.** The proof checks. The formal proof takes a shorter route in three places:
  * It does not pass to the faithful image of `G` on `X = V/Y`. The map
    `f(p) = v(p-1) + Y` is additive on the kernel `C` of `G` on `U = W/Y`, and it is
    equivariant (with a sign for `σ`). That is all the argument needs.
  * It does not apply Lemma 2.2 to the abelian group `C`. The norm equation for `C` is the
    triality identity for the frame `(τ_m, σ)`, which holds for every element of `G`
    (`norm3_tau_of_mem`, criterion (1) with `V = G`). Pushed through `f`, it gives the
    norm equation for `U ⊗ k₋` that Lemma 4.2 needs.
  * The paragraph showing that `U` is the positive line, not `k₋`, is not needed for
    the lemma as stated. `T ≠ 0` only uses that `G` acts trivially on `U`.
* **Theorem 4.6.** The proof checks. The formal proof needs less in four places:
  * Faithfulness is not needed. In the last case the draft uses it to get `M = 1` and
    `G ≅ C₃`. Instead, `M` fixes `V`, so `G = M⟨g₀⟩` acts through a group of order three.
    The operator of `g₀` satisfies `T³ = 1`, so it has a nonzero fixed vector in
    characteristic three, and that vector is fixed by all of `G`.
  * Normality of `K` in `M` is not needed when `K` fixes `v`. For `h ∈ M` and `s ∈ S`,
    `h^s h⁻¹` is the inverse of a generator of `[M,S]`, so `(vh)s = ±vh` directly.
  * `G = [G, S_m]` needs no quotient argument. `[G, S_m]` contains `M(G)`, is normal in
    `G` and is `τ_m`-stable, hence `ρ`-stable. So it contains `M(G)^ρ` and `M(G)^{ρ²}`,
    which generate `[G,S] = G`.
  * Cyclicity of `V` is not needed for the conclusion. `survival_cyclic` applies to the
    submodule `vkG`, whose positive core lies in `P_G(V) = 0`.

  The proof uses `E_m(X) = 0` only for `X = W`. Admissibility for the new frame is
  `norm3_tau_of_mem` applied to the split extension `V ⋊ G`, as the draft says.
* **Theorem 4.7.** The proof checks. The formal proof needs less in three places:
  * No least counterexample over all groups and no faithful quotients. A combined submodule
    `Y` of the same module, maximal among those with an offending constituent above it,
    replaces them. The constituent then lies inside any larger combined `Q` (`SimpleSQ.pass`,
    the step of the Jordan–Hölder theorem the draft cites), and the draft's two cases
    (`P_G(V/Y) ≠ 0`, `P_G(V/Y) = 0`) give the contradiction.
  * Only `ρ`-invariance of the kernel is used (`KerStableρ`). The translations act trivially
    on `P`, so the kernel contains `M(G)` or one of its `ρ`-conjugates. `ρ`-invariance then
    gives `M(G) ∪ M(G)^ρ ∪ M(G)^{ρ²}`, which generates `[G,S] = G`. The mark `v ≠ 0` is not
    needed either. Cyclicity alone keeps `v` outside every proper combined submodule.
  * The orbit argument does not form the socle. That `U₀ + U₀ρ + U₀ρ²` is the whole module
    (now part of `OrbitThree`), and that there are no other components, follows from
    combined-simplicity and the independence of distinct isotypic components. The kernel
    assertion is used only when the module is one isotypic component. Then the kernel on a
    simple submodule is the kernel on the whole module (`fix_isotypic`), which is
    `S`-invariant.
* **Lemma 2.2.** "Elementary abelian" and "`3`-subgroup" are not needed anywhere. Any
  abelian subgroup of `B` normalized by the ambient group is admissible. For the clause on
  sections, only `A₁/A₀` abelian is used, and `A₀ ≤ A₁` is not needed (the module is then
  `A₁/(A₀ ∩ A₁)`). Admissibility passes to quotients through which the action factors, in
  both directions.
* **Lemma 2.1.** The draft gets the last assertion by conjugating the identity by `s ∈ S`,
  which preserves the line `ku`. The formal proof shows a little more. For `s ∈ S`,
  `u(m^s-1) = ±u(m-1)s` (`act_rc_sub`), and this is `±u(m-1)` because `u(m-1)` is fixed by
  `S` (`conj_of_fixed`). So `u(m^s-1)` is again fixed by `S`, which is more than the lemma
  states. The proof of Lemma 4.3 uses this extra fact, and the formal proof of Lemma 4.3 now
  cites `quadratic_conj` there.

Mathlib has no theory of loops, groups with triality, or modular representation theory at
the level these steps need.
