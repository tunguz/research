import Turns.ReversalMixedWalkLeft
import Turns.ReversalMixedWalkRight
import Turns.ReversalMixedWalkEnd

/-! The exact leading-form comparison on the two mixed branches. -/
namespace Turns.ReversalMixed
open Walks

theorem cert_used (j : Bool) (n : ℕ) (hn : used n) : ∃ l, Certificate j n l := by
  cases j <;> rcases hn with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,cert_left2⟩
  · exact ⟨_,cert_left3⟩
  · exact ⟨_,cert_left4⟩
  · exact ⟨_,cert_left5⟩
  · exact ⟨_,cert_left7⟩
  · exact ⟨_,cert_right2⟩
  · exact ⟨_,cert_right3⟩
  · exact ⟨_,cert_right4⟩
  · exact ⟨_,cert_right5⟩
  · exact ⟨_,cert_right7⟩

variable {R k : Type*} [CommRing R] [Field k] [CharP k 3]
theorem mixedWalk (φ : R →+* k) (χ K r l : R) (hχ : φ χ = 0)
    (j : Bool) (n : ℕ) (hn : used n) :
    ∃ w : R, row j n (χ*K) (χ*r) (χ*l) = (χ*r)^n * χ^n * w ∧
      φ w = 2*A n (φ K) (φ r) (φ l) := by
  obtain ⟨_,hc⟩ := cert_used j n hn
  exact form φ hc hn χ K r l hχ

theorem mixedWalkForms (φ : R →+* k) : WalkForms φ := mixedWalk φ

end Turns.ReversalMixed
