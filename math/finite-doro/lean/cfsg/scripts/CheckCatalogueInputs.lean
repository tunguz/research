import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.HardMathSupport.Timmesfeld.Coordinator.LocalThreeSporadicRank

/-!
Re-elaborate the two hypotheses of the finite Doro catalogue theorem.
The checker compares the exported type and body of each definition below
with the corresponding definition in the proof export. No local Doro
theorem or proof of either hypothesis is imported here.
-/

namespace CatalogueControl

open TauCeti CFSG.ComponentClassification.OuterAutomorphisms

universe u

def classification : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    ∃ i : CFSGIndex, Nonempty (G ≃* i.Group)

noncomputable def conjugations (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

noncomputable abbrev quotient (G : Type*) [Group G] := MulAut G ⧸ inner G

def sporadic : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
    ∀ name : SporadicName, Nonempty (S ≃* (CFSGIndex.sporadic name).Group) →
      Nat.card (Outer S) ≤ 2

abbrev bound := CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo

end CatalogueControl
