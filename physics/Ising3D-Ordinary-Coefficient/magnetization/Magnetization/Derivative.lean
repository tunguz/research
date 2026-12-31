import Magnetization.DiskLipschitz
import Magnetization.DiskGrowth
import Magnetization.Entropy

/-!
# Derivative estimates in the square-root coordinate

Apply Cauchy's inequality on circles of radius `1/(40a)`. The distortion
exponent on any such circle exceeds its central value by at most a fixed
constant after multiplication by the scale.
-/

open Polynomial

namespace Magnetization

private theorem cauchy_second {S : ℝ[X]} {w : ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ Metric.sphere w R, ‖aeval z S‖ ≤ M) :
    ‖aeval w S.derivative.derivative‖ ≤ 2 * M / R ^ 2 := by
  have hd : deriv (fun z : ℂ ↦ aeval z S) = fun z : ℂ ↦ aeval z S.derivative :=
    funext fun _ ↦ S.deriv_aeval
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR
    S.differentiable_aeval.diffContOnCl hM
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, Polynomial.deriv_aeval] at h
  norm_num [Nat.factorial] at h
  exact h

private theorem circle_inside {a : ℝ} {z w : ℂ} (ha : 1 ≤ a)
    (hw : ‖w‖ ^ 2 ≤ 3 / 4) (hz : z ∈ Metric.sphere w (1 / (40 * a))) :
    ‖z‖ ≤ 9 / 10 := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hR : 1 / (40 * a) ≤ 1 / 40 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := norm_add_le (z - w) w
  rw [sub_add_cancel, mem_sphere_iff_norm.mp hz] at h
  linarith [show ‖w‖ ≤ 7 / 8 by nlinarith]

private theorem second_derivative_of_lipschitz {B a L : ℝ} {T : ℝ[X]}
    (hB : 0 < B) (hLip : ∀ w z : ℂ, ‖w‖ ≤ 9 / 10 → ‖z‖ ≤ 9 / 10 →
      diskGrowth (z ^ 2) ≤ diskGrowth (w ^ 2) + B * ‖z - w‖)
    (ha : 1 ≤ a) (hL : 0 ≤ L)
    (h : ∀ Y : ℂ, ‖Y‖ < 1 → ‖aeval Y T‖ ≤ L * Real.exp (0.995 * a * diskGrowth Y))
    (w : ℂ) (hw : ‖w‖ ^ 2 ≤ 3 / 4) :
    ‖aeval w (T.comp (X ^ 2)).derivative.derivative‖ ≤
      (3200 * Real.exp (B / 40)) * a ^ 2 * L * Real.exp (0.995 * a * diskGrowth (w ^ 2)) := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  let M := L * Real.exp (0.995 * a * diskGrowth (w ^ 2) + B / 40)
  have hM (z : ℂ) (hz : z ∈ Metric.sphere w (1 / (40 * a))) :
      ‖aeval z (T.comp (X ^ 2))‖ ≤ M := by
    have hsmall := circle_inside ha hw hz
    have hz1 : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]
      nlinarith [norm_nonneg z]
    rw [aeval_comp, aeval_X_pow]
    refine (h _ hz1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL)
    have hLip' := hLip w z (by nlinarith) hsmall
    rw [mem_sphere_iff_norm.mp hz] at hLip'
    have hcancel : a * (B * (1 / (40 * a))) = B / 40 := by field_simp
    linarith only [mul_le_mul_of_nonneg_left hLip' hp.le, hcancel, hB]
  refine (cauchy_second (by positivity) hM).trans_eq ?_
  unfold M
  rw [Real.exp_add]
  field_simp
  ring

/-- Uniform Cauchy bound for a group with the interpolated growth estimate. -/
theorem disk_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {a L : ℝ} {T : ℝ[X]}, 1 ≤ a → 0 ≤ L →
      (∀ Y : ℂ, ‖Y‖ < 1 → ‖aeval Y T‖ ≤ L * Real.exp (0.995 * a * diskGrowth Y)) →
      ∀ w : ℂ, ‖w‖ ^ 2 ≤ 3 / 4 →
        ‖aeval w (T.comp (X ^ 2)).derivative.derivative‖ ≤
          C * a ^ 2 * L * Real.exp (0.995 * a * diskGrowth (w ^ 2)) := by
  obtain ⟨B, hB, hLip⟩ := diskGrowth_sq_lipschitz
  refine ⟨3200 * Real.exp (B / 40), by positivity, ?_⟩
  exact fun ha hL h ↦ second_derivative_of_lipschitz hB hLip ha hL h

/-- Same bound with the binomial decay included in the exponential, as used
in the angular Taylor estimate. -/
theorem scaled_disk_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n a L : ℝ} {T : ℝ[X]}, 1 ≤ a → 0 ≤ L →
      (∀ Y : ℂ, ‖Y‖ < 1 →
        ‖aeval Y T‖ ≤ L * Real.exp (0.995 * a * diskGrowth Y - 0.999 * n * entropy (a / n))) →
      ∀ w : ℂ, ‖w‖ ^ 2 ≤ 3 / 4 →
        ‖aeval w (T.comp (X ^ 2)).derivative.derivative‖ ≤
          C * a ^ 2 * L * Real.exp (0.995 * a * diskGrowth (w ^ 2) - 0.999 * n * entropy (a / n)) := by
  obtain ⟨C, hC, hderiv⟩ := disk_derivative_bound
  refine ⟨C, hC, ?_⟩
  intro n a L T ha hL h w hw
  let D := 0.999 * n * entropy (a / n)
  have hT (Y : ℂ) (hY : ‖Y‖ < 1) :
      ‖aeval Y T‖ ≤ L * Real.exp (-D) * Real.exp (0.995 * a * diskGrowth Y) := by
    rw [mul_assoc, ← Real.exp_add, add_comm (-D), ← sub_eq_add_neg]
    exact h Y hY
  refine (hderiv ha (by positivity : 0 ≤ L * Real.exp (-D)) hT w hw).trans_eq ?_
  unfold D
  rw [sub_eq_add_neg, Real.exp_add]
  ring

end Magnetization
