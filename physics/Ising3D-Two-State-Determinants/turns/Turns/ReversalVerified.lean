import Turns.ReversalFiniteTranscription
import Turns.ReversalWalkRows
import Turns.ReversalPolesThree
import Turns.ReversalRepeatEnd

/-! # Consequences of the primary and secondary certificates

Here the polynomials are the actual normalized walks. No chart hypotheses
are needed for strict smallness of the scaled fourth moment, or for the
reduction at zero reversal residue.
-/

noncomputable section
namespace Turns.Reversal.Poles
open Walk

theorem certified_primary : Primary rootedRows :=
  Conv.archive_primary Finite.rooted_archive Finite.rooted_18 Finite.rooted_22

variable {Q : ℚ} {s : ℂ_[3]} {A B D : Mat ℂ_[3]} {p : Pt (integers ℂ_[3])}

theorem Normalized.ordinary (h : Normalized Q s A B D p) :
    letI := residue_char CycleScale.norm_three
    Ordinary rootedRows (residue ∘ p) := by
  let _ := residue_char CycleScale.norm_three
  exact ordinary_of_rows CycleScale.norm_three residue valnorm_lt certified_primary decoded
    (h.scale.imp_right And.left) h.repr h.eq

/-- The scaled fourth trace vanishes in the residue field even at a pole,
where it is not one of the initial equations. -/
theorem Normalized.fourth_small (h : Normalized Q s A B D p) :
    ‖(Q : ℂ_[3]) * s ^ 4‖ < 1 := by
  let _ := residue_char CycleScale.norm_three
  have hh := h.ordinary 4 ⟨by decide,by decide,by decide⟩ (by decide)
  have hd := decoded.eval residue p (show active 4 from ⟨by decide,by decide,by decide⟩)
  rw [ite_eq_right (by decide : (4:ℕ) ≠ 18),hh,
    show Residue.rootExponent 4 = 1 by decide,pow_one] at hd
  have he := (valnorm_lt _).mp hd.symm
  change ‖(integers ℂ_[3]).subtype (evalZ p (reduced 4))‖ < 1 at he
  rw [h.repr.trace h.eq 4 (by decide),
    show Pressure.z 4 = 1 from Pressure.z_table_le_twenty 4 (by decide),
    Int.cast_one,mul_one] at he
  exact he

theorem Normalized.at_zero_reversal (h : Normalized Q s A B D p) (hq : Q ≠ 0)
    (hr : residue (p 2) = 0) : ‖s‖ < 1 ∧ FirstCase p := by
  let _ := residue_char CycleScale.norm_three
  have ht := Finite.stratum_one h.ordinary Finite.rooted_archive hr
  have hs : ‖s‖ < 1 := by
    rcases h.scale with rfl | hlt
    · exact (unit_straight_excluded hq h (.inl ht)).elim
    · exact hlt.1
  exact ⟨hs,h.first hs ht (by_contra (h.both_units_false hq hs (.inl ht)))⟩

end Turns.Reversal.Poles
