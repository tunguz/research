import Magnetization.Model
import Magnetization.Remainder
import Magnetization.Stirling
import Magnetization.Cauchy

/-!
# Inverting the Taylor remainder at the coefficient saddle

The angular estimate contributes a factor `1 / √(n r)`. The lower bound on the
mass at the saddle cancels that factor uniformly down to the first nonzero
column. Column zero is handled by direct evaluation.
-/

open Polynomial Real

namespace Magnetization

/-- The remainder part of the inversion lemma. The hypothesis is the Taylor
bound along the circle, including the frequency group's entropy factor. -/
theorem saddle_error :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ} {a L : ℝ} {P : ℝ[X]},
      0 < n → 0 < k → a ∈ Set.Icc (0 : ℝ) n → node n k ≤ 3 / 4 → 0 ≤ L →
      (∀ θ ∈ Set.Icc (-π) π, ‖aeval (circleMap 0 (node n k) θ) P‖ ≤
        L * node n k * θ ^ 2 * exp (0.995 * a * (2 * arcosh (sqrt (diskRatio (node n k) θ))) -
          0.999 * n * entropy (a / n))) →
      |extract n k P| ≤ C / n * L * exp (-0.004 * n * entropy (a / n)) := by
  obtain ⟨A, hA, hs⟩ := stirling_lower
  obtain ⟨B, hB, hb⟩ := disk_remainder_bound
  refine ⟨A * B, by positivity, ?_⟩
  intro n k a L P hn hk ha hr' hL hP
  let r := node n k
  have hr : 0 < r := by unfold r node; positivity
  have hr1 : r < 1 := (node_mem hn k).2
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < ((n + k - 1).choose k : ℝ) := multiplicity_pos hn k
  let den := 2 * π * ((n + k - 1).choose k : ℝ) * r ^ k * (1 - r) ^ n
  have hden : 0 < den := by unfold den; positivity
  have hm : 1 ≤ A * sqrt (n * r) * den := by
    calc
      1 ≤ A * sqrt (n * r) * (((n + k - 1).choose k : ℝ) * r ^ k * (1 - r) ^ n) :=
        hs n k hn hk hr'
      _ ≤ A * sqrt (n * r) * den := by
        have hπ : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
        have hx := mul_le_mul_of_nonneg_right hπ hd.le
        rw [one_mul] at hx
        unfold den
        gcongr
  have hc : Continuous (fun θ => ‖aeval (circleMap 0 r θ) P‖) :=
    (P.differentiable_aeval.continuous.comp (continuous_circleMap 0 r)).norm
  have ht := hb hn' ha hr hr' hL hc (fun θ hθ => by
    rw [abs_norm]
    exact hP θ hθ)
  simp only [abs_norm] at ht
  have hi := (le_div_iff₀ hden).mp (cauchy_bound hn k P hr hr1)
  calc
    _ ≤ |extract n k P| * (A * sqrt (n * r) * den) :=
      le_mul_of_one_le_right (abs_nonneg _) hm
    _ = A * (sqrt (n * r) * (|extract n k P| * den)) := by ring
    _ ≤ A * (B / n * L * exp (-0.004 * n * entropy (a / n))) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hi (sqrt_nonneg _)).trans ht) hA.le
    _ = _ := by ring

end Magnetization
