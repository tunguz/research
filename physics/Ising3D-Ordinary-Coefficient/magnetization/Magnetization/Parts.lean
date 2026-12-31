import Ising.Shared.Foundations.Prelude

/-!
# Two summations by parts for a finite cosine sum

The sequence has a one-place offset and is padded by two zeros at each
end. This keeps the boundary contributions in the second differences.
-/

namespace Magnetization

open Finset

private theorem shift_sum (m : ℕ) (c : ℕ → ℝ) (h₀ : c 0 = 0) (hm : c m = 0) (z : ℂ) :
    z * (∑ j ∈ range m, (c (j+1) : ℂ) * z ^ j) = ∑ j ∈ range m, (c j : ℂ) * z ^ j := by
  have h := sum_range_succ' (fun j ↦ (c j : ℂ) * z ^ j) m
  rw [sum_range_succ, hm, h₀, Complex.ofReal_zero, zero_mul, zero_mul,
    add_zero, add_zero] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ]
  ring

/-- Multiplication by the square of the chord corresponds to the second
difference. The extra factor `z` reflects the shift of the sequence. -/
theorem cosine_second_difference (n : ℕ) (c : ℕ → ℝ)
    (h₀ : c 0 = 0) (h₁ : c 1 = 0) (h₂ : c (n + 2) = 0) (h₃ : c (n + 3) = 0)
    (z : ℂ) :
    (z - 1) ^ 2 * (∑ j ∈ Icc 1 n, (c (j+1) : ℂ) * z ^ j) =
      z * (∑ j ∈ range (n+2), ((c (j+2) - 2 * c (j+1) + c j : ℝ) : ℂ) * z ^ j) := by
  let p := fun i : ℕ ↦ ∑ j ∈ range (n+2), (c (j+i) : ℂ) * z ^ j
  have hP : (∑ j ∈ Icc 1 n, (c (j+1) : ℂ) * z ^ j) = p 1 := by
    unfold p
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega), sum_range_one,
      sum_range_succ _ (n+1)]
    simp [h₁, h₂]
  have hP₀ : z * p 1 = p 0 := shift_sum (n+2) c h₀ h₂ z
  have hP₁ : z * p 2 = p 1 := shift_sum (n+2) (fun j ↦ c (j+1)) h₁ h₃ z
  have hd : (∑ j ∈ range (n+2), ((c (j+2) - 2 * c (j+1) + c j : ℝ) : ℂ) * z ^ j) =
      p 2 - 2 * p 1 + p 0 := by
    unfold p
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring_nf
  rw [hP, hd, ← hP₀, mul_add, mul_sub, hP₁]
  ring

/-- Uniform pointwise control using the total second variation, including
both cutoff endpoints. -/
theorem norm_sq_mul_cosine_le (n : ℕ) (c : ℕ → ℝ)
    (h₀ : c 0 = 0) (h₁ : c 1 = 0) (h₂ : c (n + 2) = 0) (h₃ : c (n + 3) = 0)
    (z : Circle) :
    ‖(z : ℂ) - 1‖ ^ 2 * |∑ j ∈ Icc 1 n, c (j+1) * ((z : ℂ)^j).re| ≤
      ∑ j ∈ range (n+2), |c (j+2) - 2 * c (j+1) + c j| := by
  have hr : (∑ j ∈ Icc 1 n, c (j+1) * ((z : ℂ)^j).re) =
      (∑ j ∈ Icc 1 n, (c (j+1) : ℂ) * (z : ℂ)^j).re := by
    simp [Complex.re_sum, Complex.mul_re]
  rw [hr]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg _)).trans ?_
  rw [← norm_pow, ← norm_mul, cosine_second_difference n c h₀ h₁ h₂ h₃,
    norm_mul, Circle.norm_coe, one_mul]
  refine (norm_sum_le _ _).trans ?_
  exact sum_le_sum fun j _ ↦ by
    rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]

end Magnetization
