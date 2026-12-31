import Magnetization.FourierDefs

/-!
# The inverse square singularity in three dimensions

In sup-norm polar coordinates the unit ball has volume eight, and the
radial density is `24 t²`. This cancels the inverse square for every `t > 0`.
-/

noncomputable section
namespace Magnetization.Fourier

open MeasureTheory Set Metric

theorem inv_sq_integrableOn_ball (r : ℝ) :
    IntegrableOn (fun k => (‖k‖ ^ 2)⁻¹) (ball (0 : Momentum) r) := by
  apply (integrableOn_fun_norm_addHaar volume (f := fun t => (t ^ 2)⁻¹)).mpr
  have h : EqOn (fun t : ℝ => t ^ (Module.finrank ℝ Momentum - 1) • (t ^ 2)⁻¹)
      (fun _ => (1 : ℝ)) (Ioo 0 r) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    simp [Momentum, smul_eq_mul, ht0]
  rw [integrableOn_congr_fun h measurableSet_Ioo]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

theorem integral_inv_sq_ball {r : ℝ} (hr : 0 ≤ r) :
    (∫ k in ball (0 : Momentum) r, (‖k‖ ^ 2)⁻¹) = 24 * r := by
  let f := (Iio r).indicator (fun t => (t ^ 2)⁻¹)
  have hind : (ball (0 : Momentum) r).indicator (fun k => (‖k‖ ^ 2)⁻¹) =
      fun k => f ‖k‖ := by
    funext k
    simp [f, indicator]
  have hrad : EqOn (fun t : ℝ => t ^ (Module.finrank ℝ Momentum - 1) • f t)
      ((Iio r).indicator (fun _ => (1 : ℝ))) (Ioi 0) := by
    intro t (ht : 0 < t)
    by_cases htr : t < r <;> simp [f, Momentum, smul_eq_mul, htr, ht.ne']
  rw [← integral_indicator measurableSet_ball, hind,
    integral_fun_norm_addHaar (volume : Measure Momentum) f,
    setIntegral_congr_fun measurableSet_Ioi hrad, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hr]
  norm_num [Momentum, Measure.real, Real.volume_pi_ball _ one_pos, nsmul_eq_mul, smul_eq_mul]
  ring

end Magnetization.Fourier
