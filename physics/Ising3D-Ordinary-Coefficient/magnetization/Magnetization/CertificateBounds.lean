import Ising.Shared.Foundations.Prelude

/-! # Elementary upper bounds for the harmonic comparison on a horizontal line -/

noncomputable section

namespace Magnetization.Certificate

open Real

private lemma slope_upper {t : ℝ} (ht : 0 ≤ t) :
    (√(1+t))⁻¹ ≤ 1 - t/2 + 3*t^2/8 := by
  have h₁ : 0 ≤ 1 - t/2 + 3*t^2/8 := by nlinarith [sq_nonneg (t - 2/3)]
  have h₂ : 0 ≤ 40 - 15*t + 9*t^2 := by nlinarith [sq_nonneg (t - 5/6)]
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  linarith only [mul_nonneg (pow_nonneg ht 3) h₂]

/-- Fifth-degree bound on the entire positive half-line. -/
lemma arsinh_upper {x : ℝ} (hx : 0 ≤ x) :
    arsinh x ≤ x * (1 - x^2/6 + 3*(x^2)^2/40) := by
  have hm : Monotone (fun t : ℝ ↦ t - t^3/6 + 3*t^5/40 - arsinh t) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun t ↦ 1 - 3*t^2/6 + 3*(5*t^4)/40 - (√(1+t^2))⁻¹)
    · intro t
      simpa [Pi.sub_def, Pi.add_def] using! (((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add
        ((((hasDerivAt_id' t).pow 5).const_mul 3).div_const 40)).sub (hasDerivAt_arsinh t)
    · intro t
      dsimp
      linarith only [slope_upper (sq_nonneg t)]
  have h := hm hx
  simp at h
  linarith only [h]

lemma sqrt_error {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 + t/2 - √(1+t) ∧ 1 + t/2 - √(1+t) ≤ t^2/8 := by
  have hu : √(1+t) ≤ 1 + t/2 :=
    (sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg t]⟩)
  have hl : 1 ≤ √(1+t) := by
    exact (le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  refine ⟨sub_nonneg.mpr hu, ?_⟩
  have he : (1 + t/2 - √(1+t)) * (1 + t/2 + √(1+t)) = t^2/4 := by
    rw [mul_comm, ← sq_sub_sq, sq_sqrt (by positivity)]
    ring
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 1 + t/2 + √(1+t) - 2 by linarith)]

/-- Here `x = b z`, `t = x²`, and `s = 2 z² - 1`. -/
lemma horizontal_term_upper {x s : ℝ} (hx : 0 ≤ x) (hs : s ≤ 1) :
    (21/5) * arsinh x - (11/40) * s * x * √(1+x^2) ≤
      x * ((21/5)*(1-x^2/6 + 3*(x^2)^2/40) - (11/40)*s*(1+x^2/2) +
        (11/40)*(x^2)^2/8) := by
  obtain ⟨hp, hq⟩ := sqrt_error (sq_nonneg x)
  have h := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hp hs).trans hq) hx
  linarith only [h, arsinh_upper hx]

end Magnetization.Certificate
