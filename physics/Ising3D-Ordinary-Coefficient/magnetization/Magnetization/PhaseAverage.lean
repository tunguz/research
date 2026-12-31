import Ising.Shared.Pressure.LeeYang.CircleMoments

/-! Inversion symmetry eliminates the sine term in each shifted Fourier mode. -/

open MeasureTheory

namespace Magnetization

theorem phase_average {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hinv : μ.map (fun z ↦ z⁻¹) = μ) (z : Circle) (n : ℕ) :
    (∫ w : Circle, ((↑(z / w) : ℂ) ^ n).re ∂μ) =
      (∫ w : Circle, ((w : ℂ) ^ n).re ∂μ) * Real.cos ((n : ℝ) * (z : ℂ).arg) := by
  have hz : Complex.exp ((z : ℂ).arg * Complex.I) = (z : ℂ) := by
    simpa only [Circle.norm_coe, Complex.ofReal_one, one_mul]
      using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  have hre : ((z : ℂ) ^ n).re = Real.cos ((n : ℝ) * (z : ℂ).arg) := by
    conv_lhs => rw [← hz, ← Complex.exp_natCast_mul]
    rw [show (n : ℂ) * ((z : ℂ).arg * Complex.I) =
      (((n : ℝ) * (z : ℂ).arg : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hint : Integrable (fun w : Circle ↦ (↑(z / w) : ℂ) ^ n) μ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun w ↦ by simp)
  have hmul (w : Circle) : (↑(z / w) : ℂ) ^ n =
      (z : ℂ) ^ n * (w : ℂ) ^ (-(n : ℤ)) := by
    rw [Circle.coe_div, div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
  have hprod : (∫ w : Circle, (↑(z / w) : ℂ) ^ n ∂μ) =
      (z : ℂ) ^ n * (↑(∫ w : Circle, ((w : ℂ) ^ n).re ∂μ) : ℂ) := by
    calc
      _ = ∫ w : Circle, (z : ℂ) ^ n * (w : ℂ) ^ (-(n : ℤ)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hmul)
      _ = _ := by
        rw [integral_const_mul, Ising3D.integral_coe_zpow_of_map_inv μ hinv,
          Int.natAbs_neg, Int.natAbs_natCast]
  calc
    _ = (∫ w : Circle, (↑(z / w) : ℂ) ^ n ∂μ).re := integral_re hint
    _ = _ := by rw [hprod, Complex.re_mul_ofReal, hre, mul_comm]

end Magnetization
