import Turns.AxisMixedCheck
import Turns.AxisExclusion
import Turns.PressureCube

/-! # Shortening the mixed sign obstruction to degree 18 -/

namespace Turns.Axis
open MvPolynomial

theorem mixed_pressure {s : ℚ} (hs : s = 1 ∨ s = -1)
    (hc : MixedCert s 18 32) (a P Q R d ℓ : ℂ) :
    ¬ AgreesThrough 18 ℓ (straightDetSeries a * axisFactor a P Q R d .mixed s ^ 2) := by
  intro h
  have hm := h.pressureMatch (table_18 Pressure.coeff_eighteen)
  have hs' : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  apply mixed_no_match hs' (by decide) hc (v := axisAssignment a P Q R d .mixed) (ℓ := ℓ)
  refine ⟨rfl, fun n hl hu hn => ?_⟩
  rw [← groupedLog_eq_axisLog .mixed hs]
  have hm' := hm n hl hu hn
  obtain ⟨j,rfl⟩ := hn
  rw [← two_mul] at hm' ⊢
  rw [project_log_determinant, ← mul_assoc, mul_comm ℓ] at hm'
  exact hm'

theorem mixed_of_exact {s : ℚ} (hs : s = 1 ∨ s = -1)
    (hc : MixedCert s 18 32) : Excluded .mixed s 18 := by
  constructor
  · intro a A B F ℓ
    rw [det_fourierAdjugate]
    exact mixed_pressure hs hc _ _ _ _ _ _
  · intro a u v w x y z ℓ
    rw [det_fourierScalar]
    exact mixed_pressure hs hc _ _ _ _ _ _

end Turns.Axis
