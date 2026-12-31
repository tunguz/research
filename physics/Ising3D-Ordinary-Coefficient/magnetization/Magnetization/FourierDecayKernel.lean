import Ising.Shared.Foundations.Prelude

/-! # The one-dimensional Green kernel as a Poisson kernel -/

namespace Magnetization.Fourier

/-- At radius `exp (-a)`, the Poisson kernel is the hyperbolic form of the
lattice Green kernel. Both numerator and denominator have the common factor
`2 * exp (-a)`. -/
theorem green_kernel (a t : ℝ) :
    poissonKernel 0 (Real.exp (-a) : ℂ) (Complex.exp ((t : ℂ) * Complex.I)) =
      Real.sinh a / (Real.cosh a - Real.cos t) := by
  have h : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [poissonKernel_def, sub_zero, sub_zero,
    ← Complex.normSq_eq_norm_sq (_ - _), Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.conj_ofReal,
    Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re,
    ← mul_div_mul_left (Real.sinh a) _ (show 2 * Real.exp (-a) ≠ 0 by positivity),
    Real.sinh_eq, Real.cosh_eq]
  congr 1 <;> linear_combination -h

end Magnetization.Fourier
