import Magnetization.DiskGrowth
import Magnetization.Chord

/-!
# Lipschitz control in the square-root coordinate

The growth exponent has a cusp at positive real temperatures. In the
square-root coordinate it is the absolute value of a smooth signed
function on the open disk. This gives the uniform estimate for the
small circles used in the Cauchy derivative bound.
-/

namespace Magnetization

open Real Metric

noncomputable section

private def factorSq (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) * (‖1 - z ^ 2‖ + (1 - ‖z‖ ^ 2))

private theorem factorSq_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < factorSq z := by
  have hp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact mul_pos hp (add_pos_of_nonneg_of_pos (norm_nonneg _) hp)

private def signedGrowth (z : ℂ) : ℝ :=
  2 * arsinh (2 * z.im / sqrt (factorSq z))

private theorem growth_eq_abs {z : ℂ} (hz : ‖z‖ < 1) :
    diskGrowth (z ^ 2) = |signedGrowth z| := by
  have hp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsum : 0 < ‖1 - z ^ 2‖ + (1 - ‖z‖ ^ 2) :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) hp
  have h : 1 + (2 * z.im / sqrt (factorSq z)) ^ 2 = ‖1 - z ^ 2‖ / (1 - ‖z‖ ^ 2) := by
    rw [div_pow, sq_sqrt (factorSq_pos hz).le, factorSq]
    field_simp
    nlinarith only [chord_norm_sq z]
  rw [diskGrowth, norm_pow, ← h, ← cosh_arsinh, signedGrowth, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [← cosh_abs, arcosh_cosh (abs_nonneg _)]

private theorem smooth_signedGrowth {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ 1 signedGrowth z := by
  have hne : 1 - z ^ 2 ≠ 0 := by
    intro h
    have hnorm := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_pow] at hnorm
    nlinarith [norm_nonneg z]
  have hf : ContDiffAt ℝ 1 factorSq z := by
    have hsq : ContDiffAt ℝ 1 (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) z :=
      contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
    have hnorm : ContDiffAt ℝ 1 (fun w : ℂ ↦ ‖1 - w ^ 2‖) z :=
      (contDiffAt_const.sub (contDiffAt_id.pow 2)).norm ℝ hne
    exact hsq.mul (hnorm.add hsq)
  have him : ContDiffAt ℝ 1 Complex.im z := Complex.imCLM.contDiff.contDiffAt
  have hpos := factorSq_pos hz
  exact contDiffAt_const.mul (((contDiffAt_const.mul him).div (hf.sqrt hpos.ne')
    (sqrt_pos.mpr hpos).ne').arsinh)

/-- Uniform Lipschitz estimate for the growth exponent on the compact disk
of radius `9/10`. This includes the center and the real diameter. -/
theorem diskGrowth_sq_lipschitz :
    ∃ C : ℝ, 0 < C ∧ ∀ w z : ℂ, ‖w‖ ≤ 9 / 10 → ‖z‖ ≤ 9 / 10 →
      diskGrowth (z ^ 2) ≤ diskGrowth (w ^ 2) + C * ‖z - w‖ := by
  have h : ContDiffOn ℝ 1 signedGrowth (closedBall (0 : ℂ) (9 / 10)) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (smooth_signedGrowth (by linarith : ‖z‖ < 1)).contDiffWithinAt
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ⟨K + 1, by positivity, ?_⟩
  intro w z hw hz
  rw [growth_eq_abs (by linarith : ‖z‖ < 1), growth_eq_abs (by linarith : ‖w‖ < 1)]
  have hdist := hK.dist_le_mul z (by simpa using hz) w (by simpa using hw)
  rw [Real.dist_eq, dist_eq_norm] at hdist
  linarith [abs_sub_abs_le_abs_sub (signedGrowth z) (signedGrowth w), norm_nonneg (z - w)]

end

end Magnetization
