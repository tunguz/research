# Liebeck recognition in the finite Doro proof

12 December 2026

The earlier endpoint took the split-extension recognition statement as its
premise. [FiniteDoroCFSG.lean](DoroPilot/FiniteDoroCFSG.lean) now proves
`liebeckRecognition_of_cfsg`, `hallLiebeckRecognition_of_cfsg`, `q0_of_cfsg`
and `finiteDoro_of_cfsg` from the same five group-theoretic hypotheses.
[CheckRecognition.lean](scripts/CheckRecognition.lean) tests those signatures
after importing the public package. All five are explicit arguments in Lean.
These five inputs belong to the standalone mathlib interface. In the
[full Lean 4.36 proof](cfsg/scripts/Full.lean), both recognition statements,
Theorem 3.4 and the finite Doro theorem have no remaining inputs.

The [independent catalogue replay](cfsg/CATALOGUE_REPLAY.md) checked
the conditional proof from the two upstream statements. The proofs of
both upstream results passed ordinary Lean verification. The [source
verification report](cfsg/SOURCE_REBUILD.md) records the remaining work
on their complete dependency graphs.

## Specialization to the CFSG sources

The [separate integration package](cfsg/README.md) builds the same source
files with Lean 4.36.0 and the pinned AxiomMath and TauCeti dependencies.
Its [first specialization](cfsg/DoroIntegration/Recognition.lean) proves
the last two inputs below. The [second specialization](cfsg/DoroIntegration.lean)
uses an actual TauCeti carrier. [The case split](cfsg/DoroIntegration/Catalogue.lean)
proves the entry test for every valid Lie index, and
[the pinned calculation](cfsg/DoroIntegration/D4Structure.lean) proves
`SplitD4Structure`. The [catalogue audit](cfsg/scripts/Check.lean)
checks the implications from catalogue coverage and the sporadic
outer bound. [Full.lean](cfsg/scripts/Full.lean) applies
`CFSG.classification_finite_simple_groups` and
`CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds`.
The axiom check for each of the six declarations reports only
`propext`, `Classical.choice` and `Quot.sound`.
Only the standalone package uses the five-argument interface below.

## Exact inputs

| Hypothesis | Content and scope |
|---|---|
| [`ClassificationStatement G`](DoroPilot/SimpleGroupList.lean) | Every finite simple group in `Type` is isomorphic to some member of the indexed family `G`. The family is a parameter. |
| [`SimpleFamilyData G`](DoroPilot/SimpleGroupList.lean) | On each finite nonabelian simple member, either give the split projective D₄ model or exhibit a normal subgroup D of Aut with abelian quotient. The latter case requires either that the order of the image of D modulo inners be prime to three or that D preserve every ordinary involution class. |
| [`SplitD4Structure`](DoroPilot/FiniteDoroCFSG.lean) | For a finite field whose concrete projective group is simple, give the outer automorphism projections, torus lifts and the adjoint graph-field involution class. Details below. |
| [`GlaubermanZStar`](DoroPilot/InvolutionTranslation.lean) | An isolated involution in a finite group is central modulo a normal subgroup of odd order. |
| [`SimpleEvenOrder`](DoroPilot/InvolutionTranslation.lean) | Finite nonabelian simple groups have even order. This is the simple-group consequence of Feit–Thompson. |

The last two can be replaced by [`SimpleInvolutionFusion`](DoroPilot/InvolutionFusion.lean).
It says that each involutory automorphism of a finite nonabelian simple group
has a distinct commuting conjugate under the inner group. Lean proves this
consequence of Z* and even order. The proof of outerness itself needs neither.

The list abstraction follows the shape of
[TauCeti's classification statement](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/SpecificGroups/CFSG/Classification.lean)
at universe zero. Lean also has adapters for the formulations in
[AxiomMath's Z* file](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/LocalAnalysis/ZStar.lean)
and [odd-order file](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/FeitThompson/OddOrderTheorem.lean).
The adapters are instantiated with the actual upstream proofs in
[ZStar](cfsg/DoroIntegration/ZStar.lean) and [OddOrder](cfsg/DoroIntegration/OddOrder.lean).
A proof of coverage alone still requires separate proofs of the automorphism
facts used on the list.

## How to supply the family data

The following is the mathematical justification for the choice of interfaces.
The [checked calculations](cfsg/README.md#family-calculations) include
weaker sufficient tests in some families, in particular the square of a
linear conjugator in place of a general determinant correction.

* For groups with abelian outer group take D = Inn. This includes the
  alternating and sporadic cases. For Lie type away from split D₄ use
  D = Inndiag. The field and diagram quotient is abelian, and the only
  types requiring consideration of a diagonal factor divisible by three
  are A, ²A, E₆ and ²E₆. Use the ordinary automorphism structure and handle
  the small derived groups via their actual simple-group identifications.
  See [Kunyavskiĭ, outer automorphism groups](https://u.cs.biu.ac.il/~kunyav/bogomolov-final.pdf#page=5).
* In E₆ and ²E₆ each ambient algebraic involution class that meets the
  finite simple group meets it in one class. Inner-diagonal automorphisms
  act by ambient conjugation. See [Burness–Korhonen, Lemma 2.9(iii)](https://arxiv.org/pdf/2503.03423#page=12).
* For PSL and PSU it suffices that a lift X of a projective involution
  has a centralizer in GL or the full unitary isometry group with all
  allowed determinants. One can then correct any conjugator to determinant
  one. In odd characteristic X² is scalar. In the linear case use a
  single eigenline or, in the nonsplit case, the norm on one quadratic
  extension line. In the unitary case the eigenvalues are ±b over the
  quadratic field and N(b) is ±1. For N(b) = 1 use a nonsingular line
  in a nondegenerate eigenspace. For N(b) = −1 the two eigenspaces are
  paired totally isotropic spaces, and the determinants include every
  d^(1−q) with d nonzero. In even characteristic the center has odd order,
  so normalize to X² = 1. A linear Jordan block of size two can be scaled
  by any nonzero scalar. In the unitary case N = X − I is self-adjoint
  and square-zero. Hermitian polarization gives v with ⟨v,Nv⟩ nonzero,
  so the span of v and Nv is an invariant nondegenerate plane. Scaling it
  gives all allowed determinants by bijectivity of squaring in odd order.
  See also [Burness–Korhonen, Remark 2.15](https://arxiv.org/pdf/2503.03423#page=14).
* For split D₄ the field and isomorphism to the concrete group are part
  of the family data. The project uses the group generated by the elementary
  transformations on four hyperbolic pairs modulo scalar signs. The initial
  isomorphism need not respect either triality generator. The
  [matrix comparison](DoroPilot/D4StatedMatrix.lean) and
  [catalogue isomorphism](cfsg/DoroIntegration/SplitModel.lean) supply
  this part over the actual fixed field.

## Exceptional groups on the TauCeti list

The [exceptional cases](cfsg/README.md#family-calculations) close the ten
branches left by the previous round. One distinction matters for the next
step. The twisted group [³D₄(q)](cfsg/DoroIntegration/TrialityD4.lean)
has a field projection with inner kernel. Its occurrence as a Lie index
is excluded by the involution argument. For split D₄(q) the proof
identifies the group and retains the action. Identifying the action on
the chosen root generators requires the following additional structure.

## Split D₄ in the integration package

[`OuterData`](DoroPilot/OuterStructure.lean) asks for an outer quotient with
kernel Inn, diagram and field projections, and their indicated values on the
pinned diagram and field automorphisms. Field automorphisms act by a common
field map on the root parameters. The joint kernel has exponent dividing
two and the rotation fixes only its identity. These are the properties of
the trivial or Klein four diagonal group in the usual S₃ or S₄ factor.
See [Revin–Zavarnitsine, §2](https://arxiv.org/pdf/2508.02277#page=4).
[`TorusLifts`](DoroPilot/D4StandardTables.lean) requires a representative
of each diagonal class acting by scalar multiplication on each signed
simple root group. The [pinned isomorphism](cfsg/DoroIntegration/D4Pin.lean)
matches all eight root maps. The [normal form](cfsg/DoroIntegration/D4Normal.lean)
and [uniqueness modulo inners](cfsg/DoroIntegration/D4Rigidity.lean)
supply the two projections. The [outer data and lifts](cfsg/DoroIntegration/D4Outer.lean)
use their joint kernel.

[`GraphFieldClasses`](DoroPilot/D4StandardTables.lean) concerns a **nonidentity**
involutory field automorphism f. In Inndiag times the standard graph
reflection times f, the involutions form a single Inndiag-class. This is
the graph-field case of GLS Theorem 4.9.1, as stated in
[Burness, Proposition 3.43(i)](https://seis.bristol.ac.uk/~tb13602/docs/fpr2.pdf#page=22).
The [Lang alternative](DoroPilot/AdjointLang.lean) replaces that class
theorem by a fixed-point realization of Inndiag and surjectivity of
y ↦ y⁻¹τ(y) on the ambient group. The intended τ is the graph automorphism
times the smaller Frobenius, with τ² the defining Frobenius. Lean proves
descent of the conjugator. It also proves the [diagonal norm and correction](DoroPilot/D4Adjoint.lean)
that give an inner conjugator in the required inner coset.

## What Lean proves without the tables

1. [OuterTriality](DoroPilot/OuterTriality.lean) builds a commutative
   Moufang loop when every x⁻¹σ(x) cubes to one. Using the earlier 3-group
   result, it shows those elements generate a normal 3-group. Consequently
   both generators of a moving triality action on a finite nonabelian
   simple group are outer.
2. [DiagonalTriality](DoroPilot/DiagonalTriality.lean) compares the norm
   identities at y and xy. If ρ sends the translation x⁻¹σ(x) to a
   conjugate, that translation cubes to one. Thus any involutory translation
   forces a moved involution class. Also ρ = [σ,ρ] has order three modulo
   inners. [SimpleGroupScreen](DoroPilot/SimpleGroupScreen.lean) implements
   both obstructions. Z* and even order supply the existence of the
   involutory translation when needed.
3. [D4GraphClasses](DoroPilot/D4GraphClasses.lean) proves **exactly two**
   inner classes of involutions in Inn times the pinned reflection, for
   every finite field. The [signed swap](DoroPilot/D4OrthogonalReflection.lean)
   realizes the reflection. [Determinants](DoroPilot/D4OrthogonalSquare.lean)
   exclude lifts squaring to −I when the signs differ. The [odd displacement
   rank](DoroPilot/D4RankOdd.lean) gives [rank one or three up to sign](DoroPilot/D4SmallRank.lean).
   Lean proves [Witt extension and generation by symmetries](DoroPilot/D4OrthogonalGeneration.lean),
   the [Wall form](DoroPilot/D4Wall.lean), its [determinant calculation](DoroPilot/D4WallStep.lean),
   and [classification of the two required dimensions](DoroPilot/D4OddForms.lean).
   A [conjugator correction](DoroPilot/D4RankClasses.lean) uses fixed vectors
   of arbitrary norm to pass from orthogonal to elementary conjugacy.
4. The [second graph class](DoroPilot/D4RecognitionWitness.lean) and
   [nontrivial field twists](DoroPilot/D4RecognitionField.lean) have explicit
   root-word obstructions. The [centralizers of two graph reflections](DoroPilot/D4Factorization.lean)
   factor the whole group over every field by the Paige product-of-two-involutions
   theorem. This aligns the [ordered pair](DoroPilot/D4Recognition.lean)
   after the outer normalization. No table of order-three automorphisms,
   G₂ centralizer order or conjugacy theorem for triality complements is needed.
5. [HallConverse](DoroPilot/HallConverse.lean) proves the equivalence of
   the automorphism-subgroup and split-extension statements.
   [CFSGRecognition](DoroPilot/CFSGRecognition.lean) and
   [FiniteDoroCFSG](DoroPilot/FiniteDoroCFSG.lean) combine the implications.

## Replay

Run from `lean/DoroPilot` with the pinned toolchain.

```sh
lake build
lake env lean scripts/CheckRecognition.lean
lake env lean scripts/Axioms.lean
LEAN_NUM_THREADS=3 lake env leanchecker -v DoroPilot
```

These commands check the standalone implications. For the unconditional
conclusions follow [the CFSG verification instructions](cfsg/README.md#end-to-end-verification).
Both upstream proof terms were rechecked by the kernel, both root modules
were also compiled from source, and a [fresh import](cfsg/scripts/CheckFull.lean)
checked the expanded loop statement. The deeper CFSG dependencies are
imported as compiled Lean libraries.
