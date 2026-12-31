import Magnetization.RowKernel
import Magnetization.Approximation
import Magnetization.GroupDifferences
import Magnetization.Parts

/-!
# Poisson domination of a magnetic frequency block

Two summations by parts bound the block times the squared chord length.
Combining this with the absolute bound on the coefficients gives the
comparison directly in the spectral variable, without angle coordinates.
-/

namespace Magnetization

open Finset Real

private theorem chord_comparison {s a A E C : ℝ} (hs : 1 ≤ s) (ha : 0 < a) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (z : Circle)
    (h₀ : A ≤ 24000 * a * E) (h₂ : ‖(z : ℂ) - 1‖ ^ 2 * A ≤ C / a * E) :
    2 * A ≤ (C + 48000) * E * max (a / s) (s / a) * poisson (tanh (1 / s)) z 1 := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  let u := tanh (1 / s)
  let M := max (a / s) (s / a)
  have hu₀ : 1 / s / 2 ≤ u := (tanh_bounds (by positivity) ((div_le_one hs').mpr hs)).1
  have hu₁ : u ≤ 1 / s := (tanh_bounds (by positivity) ((div_le_one hs').mpr hs)).2
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hu₀
  have hM₀ : a * u ^ 2 ≤ M * u := by
    rw [sq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hu.le
    exact (mul_le_mul_of_nonneg_left hu₁ ha.le).trans
      (by rw [← mul_div_assoc, mul_one]; exact le_max_left _ _)
  have hM₂ : 1 / (2 * a) ≤ M * u := by
    calc
      _ = (s / a) * (1 / s / 2) := by field_simp
      _ ≤ M * u := mul_le_mul (le_max_right _ _) hu₀ (by positivity) (by unfold M; positivity)
  have hfold : fold z ≤ 1 := by
    have h := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe, abs_le] at h
    unfold fold
    linarith
  have hd : ‖(z : ℂ) - 1‖ ^ 2 = 4 * (1 - fold z) := by
    rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (Circle.norm_coe _), fold]
    ring
  rw [hd] at h₂
  have htail : 2 * A * (1 - fold z) ≤ C * E * (M * u) := by
    calc
      _ ≤ C / a * E / 2 := by linarith only [h₂]
      _ = C * E * (1 / (2 * a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM₂ (by positivity)
  have hmain : 2 * A * fold z * u ^ 2 ≤ 48000 * E * (M * u) := by
    calc
      _ ≤ 2 * (24000 * a * E) * u ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (mul_le_of_le_one_right (by positivity) hfold).trans
          (mul_le_mul_of_nonneg_left h₀ (by norm_num))
      _ = 48000 * E * (a * u ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM₀ (by positivity)
  rw [poisson, div_one, ← mul_div_assoc,
    le_div_iff₀ (poisson_den_pos hu (tanh_lt_one _) z)]
  change 2 * A * (1 - fold z * (1 - u ^ 2)) ≤ (C + 48000) * E * M * u
  linarith only [htail, hmain]

private theorem block_direct (c : ℕ → ℝ) (n : ℕ) (z : Circle) :
    |∑ j ∈ Icc 1 n, c j * ((z : ℂ) ^ j).re| ≤ ∑ j ∈ Icc 1 n, |c j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_pow, Circle.norm_coe, one_pow]

/-- Apply the two-summation identity to the zero-extended coefficient array. -/
private theorem group_by_parts (n i : ℕ) (z : Circle) :
    ‖(z : ℂ) - 1‖ ^ 2 * |∑ j ∈ Icc 1 n, groupCoeff n i j * ((z : ℂ)^j).re| ≤
      ∑ j ∈ range (n+2), |groupSeq n i (j+2) - 2 * groupSeq n i (j+1) + groupSeq n i j| := by
  have he : (∑ j ∈ Icc 1 n, groupCoeff n i j * ((z : ℂ)^j).re) =
      ∑ j ∈ Icc 1 n, groupSeq n i (j+1) * ((z : ℂ)^j).re := by
    refine sum_congr rfl fun j hj ↦ ?_
    have := (mem_Icc.mp hj).1
    simp [groupSeq, show 2 ≤ j+1 by omega]
  rw [he]
  exact norm_sq_mul_cosine_le n (groupSeq n i) (by simp [groupSeq]) (by simp [groupSeq])
    (groupSeq_zero i (by omega)) (groupSeq_zero i (by omega)) z

/-- The estimate preceding the use of the positive residual measure in §4.2. -/
theorem group_kernel_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ i : ℕ, let a := (1.001 : ℝ)^i;
      a ≤ n → ∀ z : Circle, |2 * ∑ j ∈ Icc 1 n, groupCoeff n i j * ((z : ℂ)^j).re| ≤
        C * exp (-0.999 * n * entropy (a/n)) * max (a / sqrt n) (sqrt n / a) *
          poisson (tanh (1 / sqrt n)) z 1 := by
  obtain ⟨C, hC, hdiff⟩ := groupCoeff_diff_bound
  refine ⟨C + 48000, by positivity, ?_⟩
  intro n hn i a ha z
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : 1 ≤ sqrt n := one_le_sqrt.mpr (by exact_mod_cast hn)
  exact chord_comparison hs (by unfold a; positivity) (abs_nonneg _) (exp_pos _).le hC.le z
    ((block_direct _ _ _).trans (groupCoeff_sum_le hn i))
    ((group_by_parts n i z).trans (hdiff hn i ha))

end Magnetization
