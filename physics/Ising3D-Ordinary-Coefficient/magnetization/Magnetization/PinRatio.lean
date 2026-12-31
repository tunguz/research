import Ising.Shared.Foundations.Prelude

/-! Scalar comparisons in the deletion and pinning argument of Section 3. -/

namespace Magnetization

/-- On the boundary, choose the phase which aligns the ratio with the
positive real axis. The comparison there bounds the magnitude of the ratio. -/
theorem pin_ratio {q : ℂ} {q₀ : ℝ} (hqn : 0 ≤ q₀) (_hqs : q₀ < 1)
    (hb : ∀ u : ℂ, ‖u‖ = 1 → 1 + u*q ≠ 0 ∧
      (1 - q₀)/(1+q₀) ≤ ((1 - u*q)/(1+u*q)).re) : ‖q‖ ≤ q₀ := by
  by_cases hz : q = 0
  · simpa [hz] using hqn
  have hu : ‖(‖q‖ : ℂ) / q‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  have h := (hb _ hu).2
  rw [div_mul_cancel₀ _ hz, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  linarith

/-- A single field with strictly positive real part. The unit phase ratio
comes from flipping all remaining spins in the two pinned sums. -/
theorem pin_single {q a w : ℂ} {a₀ r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hw : ‖w‖ = r) (hq : ‖q‖ = 1) (ha0 : 0 ≤ a₀) (ha : a₀ ≤ a.re) :
    1 + w*q ≠ 0 ∧ a₀ * ((1-r)/(1+r)) ≤ ((a-w*q*(star a))/(1+w*q)).re := by
  have hz : ‖w*q‖ = r := by rw [norm_mul, hq, hw, mul_one]
  have hd : 1 + w*q ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hz
    linarith
  refine ⟨hd, ?_⟩
  have hd' : Complex.normSq (1 + w*q) ≤ (1+r)^2 := by
    rw [Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (norm_add_le _ _).trans_eq (by rw [norm_one, hz])
  have he : ((a-w*q*(star a))/(1+w*q)).re =
      a.re * (1-r^2) / Complex.normSq (1+w*q) := by
    rw [Complex.div_re, ← add_div, ← hz, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.star_def, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
    ring
  rw [he, le_div_iff₀ (Complex.normSq_pos.mpr hd)]
  calc
    _ ≤ a₀ * ((1-r)/(1+r)) * (1+r)^2 :=
      mul_le_mul_of_nonneg_left hd' (mul_nonneg ha0 (div_nonneg (sub_nonneg.mpr hr'.le) (by positivity)))
    _ = a₀ * (1-r^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (by nlinarith)

/-- The real comparison at intermediate radius is nonnegative as soon as
the pinned and deleted values are nonnegative. -/
theorem pin_real {q₀ a₀ b₀ r : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 ≤ q₀)
    (ha : 0 ≤ a₀) (hb : 0 ≤ (a₀ + b₀)/(1+q₀)) : 0 ≤ (a₀ + r*b₀)/(1+r*q₀) := by
  rw [le_div_iff₀ (by positivity), zero_mul] at hb ⊢
  nlinarith

end Magnetization
