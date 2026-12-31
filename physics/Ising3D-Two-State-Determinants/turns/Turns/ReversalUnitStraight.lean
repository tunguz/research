import Turns.ReversalWalkTensorBridge
import Turns.StraightUnit

/-! # Both straight strata contradict matching at unit scale

The tensor is reduced only after taking the norm integrally. Equality of
logarithmic derivatives after reduction would lose all third powers.
-/
noncomputable section
namespace Turns.Reversal.Poles
open Walk ReversalTensor LaurentNorm

theorem isStraight_of_strata {F : Type*} [Field F] [CharP F 3] {r : Pt F}
    (h : Stratum1 r ∨ Stratum2 r) : IsStraight r := by
  rcases h with ⟨hb, hr, he, hg, hh, hi⟩ | ⟨_, hb, he, hg, hi, hh, hd⟩
  · exact ⟨hb,he,hg,hi,by rw [hr, mul_zero, hh],Or.inl hr⟩
  · have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
    refine ⟨hb, he, hg, hi, hh, Or.inr ?_⟩
    linear_combination 4 * hd + (r 0)^2 * h3

theorem unit_straight_excluded {Q : ℚ} (hq : Q ≠ 0)
    {A B D : Mat ℂ_[3]} {p : Pt (integers ℂ_[3])}
    (h : Normalized Q 1 A B D p)
    (hS : Stratum1 (residue ∘ p) ∨ Stratum2 (residue ∘ p)) : False := by
  let _ := residue_char CycleScale.norm_three
  have hh := solves (constant_series (restore p))
  apply StraightUnit.norm_nonconstant residue (s := 1) (by simp)
    (h.pressureRows hq (by simp)) hh.1 hh.eq
  rw [map_norm_series, straight_norm (isStraight_of_strata hS)]

end Turns.Reversal.Poles
