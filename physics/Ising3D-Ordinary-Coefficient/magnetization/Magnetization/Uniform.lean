import Magnetization.Localization
import Magnetization.Limits

/-! # Combining the analytic estimates -/
open IsingGalois
noncomputable section
namespace Magnetization

def FieldEstimate : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ h ∈ Set.Ioc (0:ℝ) 1, response h ≤ D * fieldRate h

theorem field_estimate_of_pointwise
    (h : ∃ A : ℝ, 0 < A ∧ ∀ y ∈ Set.Ioc (0:ℝ) 1, ∀ h ∈ Set.Ioc (0:ℝ) 1,
      magnetization y h - spontaneousMag y ≤ A * fieldRate h) : FieldEstimate := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,fun x hx => csSup_le ?_ ?_⟩
  · exact (Set.nonempty_Ioc.mpr zero_lt_one).image _
  · rintro _ ⟨y,hy,rfl⟩
    exact h y hy x hx

theorem field_mem {n : ℕ} (hn : 0 < n) : 1 / Real.sqrt n ∈ Set.Ioc (0:ℝ) 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (Real.one_le_sqrt.mpr h)⟩

/-- The transfer bound has no dependency on an explicit rate of response. -/
def ResponseEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Ico (0:ℝ) 1,
    |entry n (column n y) - M y| ≤ A * response (1 / Real.sqrt n)

theorem response_estimate_of_derivative (hT : DerivativeEstimate)
    (hΔ : ∀ n : ℕ, 0 < n → 0 ≤ response (1 / Real.sqrt n))
    (hrow : ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Icc (0:ℝ) (3/4),
      |(row n).eval y - M y| ≤ 8 * response (1 / Real.sqrt n))
    (hhot : ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Ioo (3/4:ℝ) 1, entry n (column n y) = M y) : ResponseEstimate := by
  obtain ⟨C,hC,hb⟩ := (hT.invert hΔ).transfer hΔ
  refine ⟨C+8,by positivity,fun n hn => ?_⟩
  · intro y hy
    rcases le_or_gt y (3/4) with h | h
    · have hy' : y ∈ Set.Icc (0:ℝ) (3/4) := ⟨hy.1,h⟩
      rw [add_mul]
      exact (abs_sub_le _ ((row n).eval y) _).trans (add_le_add (hb n hn y hy') (hrow n hn y hy'))
    · rw [hhot n hn y ⟨h,hy.2⟩, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (hΔ n hn)

theorem ResponseEstimate.quantitative (h : ResponseEstimate)
    (hf : FieldEstimate) : UniformEstimate := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨D,hD,hf⟩ := hf
  refine ⟨A,A*D,hA,by positivity,fun n hn => ⟨h n hn,?_⟩⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hf _ (field_mem hn)).trans (mul_le_mul_of_nonneg_left (fieldRate_le_rate hn) hD.le)) hA.le

end Magnetization
