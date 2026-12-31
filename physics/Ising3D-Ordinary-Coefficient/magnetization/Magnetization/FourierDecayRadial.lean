import Ising.Shared.Foundations.Prelude

/-!
# The radial majorant for the Green function

The sup-norm unit ball in the two transverse coordinates has area four.
In polar coordinates the radial density is therefore `8r`, which cancels
the singularity of `exp (-b * r) / r`.
-/

open MeasureTheory Set

namespace Magnetization.Fourier

/-- Radial integral estimate for the two remaining Fourier coordinates. -/
theorem green_radial (b : ℝ) (hb : 0 < b) :
    Integrable (fun y : Fin 2 → ℝ => Real.exp (-b * ‖y‖) / ‖y‖) ∧
      (∫ y : Fin 2 → ℝ, Real.exp (-b * ‖y‖) / ‖y‖) ≤ 8 / b := by
  let f (r : ℝ) := Real.exp (-b * r) / r
  have hrad : EqOn (fun r : ℝ => r ^ (Module.finrank ℝ (Fin 2 → ℝ) - 1) • f r)
      (fun r => Real.exp (-b * r)) (Ioi 0) := by
    intro r (hr : 0 < r)
    simp [f, smul_eq_mul, mul_div_cancel₀ _ hr.ne']
  constructor
  · apply (integrable_fun_norm_addHaar volume (f := f)).mpr
    rw [integrableOn_congr_fun hrad measurableSet_Ioi]
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0
  · rw [integral_fun_norm_addHaar (volume : Measure (Fin 2 → ℝ)) f,
      setIntegral_congr_fun measurableSet_Ioi hrad,
      integral_exp_mul_Ioi (neg_neg_of_pos hb)]
    norm_num [Measure.real, Real.volume_pi_ball _ one_pos, nsmul_eq_mul, smul_eq_mul]
    exact le_of_eq (by ring)

end Magnetization.Fourier
