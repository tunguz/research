import Magnetization.FourierDecayKernel

/-! # The one-dimensional Green function
Use the Poisson formula on monomials at radius `exp (-a)` to evaluate the Fourier modes.
-/

noncomputable section
namespace Magnetization.Fourier

open MeasureTheory Real
open scoped ComplexConjugate

private theorem green_poisson_moment (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫ t in Set.Ioc (-π) π, (poissonKernel 0 (Real.exp (-a) : ℂ)
        (Complex.exp ((t : ℂ) * Complex.I))) • (Complex.exp ((t : ℂ) * Complex.I)) ^ n)
      = ((2 * π : ℝ) : ℂ) * (Real.exp (-a) : ℂ) ^ n := by
  have hf : DiffContOnCl ℂ (fun z : ℂ ↦ z ^ n) (Metric.ball 0 1) :=
    Differentiable.diffContOnCl (by fun_prop)
  have hw : (Real.exp (-a) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_neg_of_pos ha
  have H := hf.circleAverage_poissonKernel_smul hw
  rw [Real.circleAverage_eq_integral_add (-π),
    inv_smul_eq_iff₀ Real.two_pi_pos.ne'] at H
  rw [intervalIntegral.integral_comp_add_right
      (fun t ↦ (poissonKernel 0 (Real.exp (-a) : ℂ) • (fun z : ℂ ↦ z ^ n)) (circleMap 0 1 t)),
    zero_add, show 2 * π + -π = π by ring,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)] at H
  simpa only [Pi.smul_apply', circleMap_zero, Complex.ofReal_one, one_mul, Complex.real_smul]
    using H

private theorem green_coeff_nat (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫ t in Set.Ioc (-π) π, Complex.exp (Complex.I * (↑(t * (n : ℝ)) : ℂ)) /
      ((2 * (Real.cosh a - Real.cos t) : ℝ) : ℂ)) =
      (((2 * π) * (Real.exp (-(n : ℝ) * a) / (2 * Real.sinh a)) : ℝ) : ℂ) := by
  have hs : (Real.sinh a : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_ne_zero.mpr ha.ne')
  have h (t : ℝ) : Complex.exp (Complex.I * (↑(t * (n : ℝ)) : ℂ)) /
      ((2 * (Real.cosh a - Real.cos t) : ℝ) : ℂ) =
      ((poissonKernel 0 (Real.exp (-a) : ℂ) (Complex.exp ((t : ℂ) * Complex.I))) •
        (Complex.exp ((t : ℂ) * Complex.I)) ^ n) / ((2 * Real.sinh a : ℝ) : ℂ) := by
    rw [green_kernel, Complex.real_smul, ← Complex.exp_natCast_mul,
        Complex.ofReal_mul, Complex.ofReal_natCast, show Complex.I * ((t : ℂ) * n) =
          (n : ℂ) * ((t : ℂ) * Complex.I) by ring, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_div]
    field_simp
  simp_rw [h]
  rw [integral_div, green_poisson_moment a ha, ← Complex.ofReal_pow, ← Real.exp_natCast_mul,
    neg_mul, mul_neg]
  push_cast
  ring

/-- The Fourier coefficient of the one-dimensional Green kernel at any integer mode.
The angular measure on the left is unnormalized Lebesgue measure. -/
theorem green_coeff (a : ℝ) (ha : 0 < a) (m : ℤ) :
    (∫ t in Set.Ioc (-π) π, Complex.exp (Complex.I * (↑(t * (m : ℝ)) : ℂ)) /
      ((2 * (Real.cosh a - Real.cos t) : ℝ) : ℂ)) =
      (((2 * π) * (Real.exp (-(m.natAbs : ℝ) * a) / (2 * Real.sinh a)) : ℝ) : ℂ) := by
  rcases Int.natAbs_eq m with hm | hm
  · conv_lhs => rw [hm, Int.cast_natCast]
    exact green_coeff_nat a ha _
  · have h (t : ℝ) : Complex.exp (Complex.I * (↑(t * (m : ℝ)) : ℂ)) /
        ((2 * (Real.cosh a - Real.cos t) : ℝ) : ℂ) =
        conj (Complex.exp (Complex.I * (↑(t * (m.natAbs : ℝ)) : ℂ)) /
          ((2 * (Real.cosh a - Real.cos t) : ℝ) : ℂ)) := by
      conv_lhs => rw [hm, Int.cast_neg, Int.cast_natCast, mul_neg, Complex.ofReal_neg, mul_neg]
      rw [map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofReal, neg_mul]
    simp_rw [h]
    rw [integral_conj, green_coeff_nat a ha, Complex.conj_ofReal]

end Magnetization.Fourier
