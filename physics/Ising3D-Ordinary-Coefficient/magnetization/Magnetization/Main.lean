import Magnetization.Qualitative
import Magnetization.Temperature
import Magnetization.GroupModel
import Magnetization.RowContinuity
import Magnetization.Ordered
import Magnetization.PairLimit

/-!
# The ordinary-coefficient theorem

The response estimate separates the extraction argument from Appendix A.
Continuity suffices for qualitative convergence. The quantitative response
estimate gives the rate and also supplies continuity.
-/
open Filter Topology IsingGalois
noncomputable section
namespace Magnetization

theorem row_error (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |(row n).eval y - M y| ≤ 8 * response (1 / Real.sqrt n) := by
  rcases hy.1.eq_or_lt with he | hp
  · subst y
    rw [row_zero hn, M, ite_eq_left rfl, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (response_at_scale_nonneg n hn)
  have h := real_row_bound hp hy.2 hn
  rw [abs_of_nonneg h.1]
  exact h.2.trans (mul_le_mul_of_nonneg_left
    (le_response ⟨hp,hy.2⟩ (field_mem hn).1) (by norm_num))

/-- The first uniform inequality. The constant works even when the
temperature varies with n, including across the transition. -/
theorem ordinary_response : ResponseEstimate := by
  have ht := localize real_groups complex_temperature exact_division response_at_scale
  exact response_estimate_of_derivative ht response_at_scale_nonneg
    (fun n hn y hy => row_error n hn y ⟨hy.1,by linarith [hy.2]⟩)
    (fun _ hn _ hy => exact_hot hn hy.1 hy.2)

/-- The argument via Dini's theorem in Section 3. -/
theorem ordinary_limit_of_continuity (hc : ContinuousOn M (Set.Icc 0 1)) :
    TendstoUniformlyOn (fun n y => entry n (column n y)) M atTop (Set.Ico (0:ℝ) 1) :=
  ordinary_response.qualitative hc

theorem ordinary_of_field (hf : FieldEstimate) : UniformEstimate :=
  ordinary_response.quantitative hf

theorem grid_of_field (hf : FieldEstimate) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n →
      ∀ k : ℕ, |entry n k - M (node n k)| ≤ B * rate n :=
  (ordinary_of_field hf).grid

theorem moving_of_field (hf : FieldEstimate) {k : ℕ → ℕ} {y : ℝ}
    (hy : Tendsto (fun n => node n (k n)) atTop (𝓝 y)) :
    Tendsto (fun n => entry n (k n)) atTop (𝓝 (M y)) :=
  moving_of_row_bound row_error hf (ordinary_of_field hf) hy

theorem wang_of_field (hf : FieldEstimate) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ j ≤ 6*n,
      |Pairs.wang n j (ordinary n) - M ((1 - j/(6*(n:ℝ)))^2)| < ε :=
  (ordinary_of_field hf).wang (continuous_of_row_bound row_error hf)
    (fun _ hx => hot hx.1 hx.2)

end Magnetization
