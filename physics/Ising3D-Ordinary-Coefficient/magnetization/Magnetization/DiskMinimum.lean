import Ising.Shared.Foundations.Prelude

/-! The minimum principle in the deletion/pinning argument of Section 3. -/

open Metric

namespace Magnetization

/-- For a pole-free single-site response, the real lower bound on the circle
extends to the closed disk by applying the maximum principle to `exp (-F)`. -/
theorem disk_lower_bound {q a b : ℂ} {c : ℝ} (hq : ‖q‖ < 1)
    (hb : ∀ u : ℂ, ‖u‖ = 1 → c ≤ ((a + u * b) / (1 + u * q)).re)
    {u : ℂ} (hu : ‖u‖ ≤ 1) : c ≤ ((a + u * b) / (1 + u * q)).re := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (-((a + z * b) / (1 + z * q)))
  have hd : DifferentiableOn ℂ f (closedBall 0 1) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    have hne : 1 + z * q ≠ 0 := by
      have hlt : ‖z * q‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg q) hz').trans_lt hq
      intro h
      have he : z * q = -1 := by linear_combination h
      simp [he] at hlt
    apply DifferentiableAt.differentiableWithinAt
    unfold f
    fun_prop (disch := exact hne)
  have bound (z : ℂ) :
      ‖f z‖ ≤ Real.exp (-c) ↔ c ≤ ((a + z * b) / (1 + z * q)).re := by
    rw [show f z = _ from rfl, Complex.norm_exp, Complex.neg_re, Real.exp_le_exp, neg_le_neg_iff]
  apply (bound u).mp
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball subset_rfl) ?_ ?_
  · intro z hz
    exact (bound z).mpr (hb z (by simpa [mem_sphere] using frontier_ball_subset_sphere hz))
  · simpa [closure_ball _ one_ne_zero, mem_closedBall] using hu

end Magnetization
