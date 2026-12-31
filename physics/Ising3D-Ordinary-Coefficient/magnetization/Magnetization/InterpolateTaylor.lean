import Magnetization.Interpolation
import Magnetization.Derivative
import Magnetization.Taylor

/-!
# From a termwise majorant to the Taylor bounds

The three-lines interpolation removes the factor `a²` from the complex
bound. The second derivative estimate on circles of radius proportional
to `1/a` then contributes precisely the factor `a²` used in inversion.
-/

open Polynomial

namespace Magnetization

/-- Both Taylor bounds for a polynomial group. Here `L` is the prefactor
in the real estimate with the entropy decay factored out. -/
theorem interpolate_taylor :
    ∃ C : ℝ, 0 < C ∧ ∀ {n a L : ℝ} {T : ℝ[X]}, 1 ≤ a → 0 ≤ L →
      (∀ y : ℝ, y ∈ Set.Ico (0 : ℝ) 1 →
        |T.eval y| ≤ L * Real.exp (-0.999 * n * entropy (a / n))) →
      (∀ Y : ℂ, ‖Y‖ < 1 → ‖aeval Y T‖ ≤ L * a ^ 2 *
        Real.exp (0.99 * 1.001 ^ 2 * a * diskGrowth Y - 0.999 * n * entropy (a / n))) →
      TaylorBounds T n a (C * a ^ 2 * L) := by
  obtain ⟨A, hA, hinter⟩ := interpolate_polynomial
  obtain ⟨B, hB, hder⟩ := scaled_disk_derivative_bound
  refine ⟨B * A, by positivity, ?_⟩
  intro n a L T ha hL hreal hterm
  have hint (Y : ℂ) (hY : ‖Y‖ < 1) :
      ‖aeval Y T‖ ≤ A * L * Real.exp (0.995 * a * diskGrowth Y - 0.999 * n * entropy (a / n)) := by
    refine (hinter (zero_le_one.trans ha) (by positivity) hreal ?_ Y hY).trans_eq ?_
    · intro Z hZ
      refine (hterm Z hZ).trans_eq ?_
      rw [sub_eq_add_neg, Real.exp_add, neg_mul, neg_mul]
      ring
    · rw [sub_eq_add_neg, Real.exp_add, neg_mul, neg_mul]
      ring
  refine TaylorBounds.of_complex (by positivity) fun z hz ↦ ?_
  have h := hder ha (by positivity) hint z hz
  rw [diskGrowth, norm_pow] at h
  refine h.trans_eq ?_
  ring

end Magnetization
