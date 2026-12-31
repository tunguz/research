import Turns.ReversalLast

/-!
# Direct route with a prescribed rational multiplier

The multiplier is carried unchanged into a number field. This route never
needs to deduce rationality from an identity at an unspecified multiplier.
-/
namespace Turns.Reversal.Straight.Taylor
open Walk Poles

theorem Identities.fixed (h : Identities ℂ_[3]) (q : ℚ) (A B C : Mat ℂ) :
    ¬ IsingIdentity (algebraMap ℚ ℂ q) (rule A C fun _ _ => B) := by
  intro hi
  have hq : q ≠ 0 := fun he => hi.nonzero (by rw [he, map_zero])
  have hu := (uniform_over_iff q).mpr ⟨A,C,B,hi⟩
  obtain ⟨x⟩ := repeated_of_uniform hq hu
  exact (h.empty (div_ne_zero (by norm_num) hq)).false x

theorem Identities.quarter (h : Identities ℂ_[3]) (A B C : Mat ℂ) :
    (1/4 : ℂ) • ctLogDet (rule A C fun _ _ => B) ≠
      PowerSeries.map (algebraMap ℚ ℂ) Pressure.series := by
  have hf := h.fixed (1/4) A B C
  rw [map_div₀, map_one, map_ofNat] at hf
  exact hf

end Turns.Reversal.Straight.Taylor
