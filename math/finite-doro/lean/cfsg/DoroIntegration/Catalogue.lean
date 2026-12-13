import DoroIntegration.Screen
import DoroIntegration.Alternating
import DoroIntegration.TypeAOne
import DoroIntegration.Linear
import DoroIntegration.SplitModel
import DoroIntegration.EvenSymplectic
import DoroIntegration.OddOrthogonal
import DoroIntegration.Suzuki
import DoroIntegration.SymplecticTwo
import DoroIntegration.UnitarySquares
import DoroIntegration.TwistedOrthogonal
import DoroIntegration.E6
import DoroIntegration.ExceptionalEFG
import DoroIntegration.TrialityD4
import DoroIntegration.ReeSmall
import DoroIntegration.ReeLarge
import DoroIntegration.Tits
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.HardMathSupport.Timmesfeld.Coordinator.LocalThreeSporadicRank

/-! # Applying the ordinary group tests to the actual TauCeti list -/

namespace Doro.Imported

open TauCeti

/-- Use AxiomMath's actual proposition. Its proof is a separate, much bigger import. -/
abbrev SporadicBound := CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo

theorem sporadic_entry (sp : SporadicBound) (name : SporadicName) :
    Entry (CFSGIndex.sporadic name).Group := by
  left
  apply familyEntry_of_outer_le_four
  intro _ hs hn
  simp only [isMulCommutative_iff, not_forall] at hn
  exact (sp _ hs hn name ⟨MulEquiv.refl _⟩).trans (by decide : 2 ≤ 4)

theorem typeA_entry (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.A r q,hv⟩) := by
  have hr : 1 ≤ r := hv.1.1
  by_cases one : r = 1
  · subst r
    exact entry_of_squares (linear_typeA_one q hv)
  · exact entry_of_squares (linear_typeA r q hv (by omega))

theorem suzuki_entry (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.suzuki m,hv⟩) := by
  right
  intro r _ _ _ t ht
  exact suzuki_involutions_conjugate m hv _ _ ((r.orderOf_eq t).trans ht) ht

theorem typeB_entry (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.B r q,hv⟩) := by
  have hr2 : 2 ≤ r := hv.1.1
  by_cases h : r = 2
  · subst r
    exact entry_of_outPNice (symplectic_typeB_two q hv)
  have hr : 3 ≤ r := by omega
  by_cases hp : q.p = 2
  · exact entry_of_outPNice (symplectic_typeB r q hv hp hr)
  · exact odd_typeB r q hv hp hr

/-- Every valid Lie index satisfies the entry test. Split D₄ supplies the
model itself. All other branches rule out movement of involution classes
or supply ordinary automorphism data. -/
theorem lie_entry (i : ValidLieTypeIndex) : Entry i.Group := by
  obtain ⟨g,hv⟩ := i
  cases g with
  | A r q => exact typeA_entry r q hv
  | twistedA r q => exact unitary_twistedA_all r q hv
  | B r q => exact typeB_entry r q hv
  | C r q => exact entry_of_outPNice (symplectic_typeC r q hv)
  | D r q =>
    have hr : 4 ≤ r := hv.1
    by_cases h4 : r = 4
    · subst r
      exact .inl (familyEntry_typeD4 q hv)
    · exact split_typeD r q hv (by omega)
  | twistedD r q => exact twisted_typeD r q hv
  | suzuki m => exact suzuki_entry m hv
  | E6 q => exact typeE6_entry q hv
  | E7 q => exact typeE7_entry q hv
  | E8 q => exact typeE8_entry q hv
  | F4 q => exact typeF4_entry q hv
  | G2 q => exact typeG2_entry q hv
  | twistedE6 q => exact twistedE6_entry q hv
  | trialityD4 q => exact triality_typeD4 q hv
  | reeG2 m => exact reeG2_entry m hv
  | reeF4 m => exact reeF4_entry m hv
  | tits => exact tits_entry hv

theorem entries (sp : SporadicBound) :
    ∀ i : CFSGIndex, Entry i.Group
  | .cyclic p _ => Or.inl (familyEntry_cyclic p)
  | .alternating n hn => Or.inl (familyEntry_alternating n hn)
  | .lie i => lie_entry i
  | .sporadic name => sporadic_entry sp name

end Doro.Imported
