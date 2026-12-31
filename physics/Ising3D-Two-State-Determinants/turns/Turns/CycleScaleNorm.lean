import Turns.CycleScaleRing

/-!
# Comparing integral reduction with the ultrametric norm at three
-/

namespace Turns.CycleScale

theorem norm_lt_one_iff (x : F) : ‖x‖ < 1 ↔ Valued.v x < 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact Valued.toNormedField.norm_lt_one_iff

theorem norm_le_one_iff (x : F) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact Valued.toNormedField.norm_le_one_iff

theorem norm_small (x : O) : ‖ι x‖ < 1 ↔ ρ x = 0 := by
  rw [norm_lt_one_iff, rho_zero]
  exact ⟨fun h hu => h.ne ((PadicComplexInt.integers 3).one_of_isUnit hu), val_small⟩

theorem norm_integral (x : O) : ‖ι x‖ ≤ 1 :=
  (norm_le_one_iff _).mpr ((PadicComplexInt.integers 3).map_le_one _)

theorem norm_unit (x : O) : ‖ι x‖ = 1 ↔ IsUnit x := by
  rw [← rho_unit, Ne, ← norm_small, not_lt]
  exact ⟨fun h => h.ge, le_antisymm (norm_integral x)⟩

theorem norm_three : ‖(3 : F)‖ < 1 := by
  rw [norm_lt_one_iff]
  simpa only [map_ofNat] using val_three

end Turns.CycleScale
