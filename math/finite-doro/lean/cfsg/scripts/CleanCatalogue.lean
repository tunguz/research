import DoroPilot.Statement
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
A clean reference for the entire type of the catalogue implication.
The imports are rebuilt from source. Restate just the four definitions
below so that neither the CFSG libraries nor DoroIntegration are on the
import path. This module states a proposition and does not prove it.
-/

namespace CFSG.ComponentClassification.OuterAutomorphisms

noncomputable def inner (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

noncomputable abbrev Outer (G : Type*) [Group G] := MulAut G ⧸ inner G

end CFSG.ComponentClassification.OuterAutomorphisms

namespace CFSG.HardMathSupport.Timmesfeld.Coordinator

open CFSG.ComponentClassification.OuterAutomorphisms

def SporadicOuterLeTwo : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
    ∀ name : TauCeti.SporadicName, Nonempty (S ≃* (TauCeti.CFSGIndex.sporadic name).Group) →
      Nat.card (Outer S) ≤ 2

end CFSG.HardMathSupport.Timmesfeld.Coordinator

abbrev Doro.Imported.SporadicBound :=
  CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo

def CleanCatalogue.statement : Prop :=
  TauCeti.ClassificationStatement.{0} → Doro.Imported.SporadicBound → Doro.FiniteDoro
