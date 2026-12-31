import Ising.Shared.Foundations.Prelude

/-!
# Coefficient bounds for the pinned-site quotient

For a polynomial denominator Q with Q(0) = 1, removing the constant term
from P/Q corresponds to replacing P by (P − P(0)Q)/X. This gives the
Cauchy integral for the same formal division used in the lattice model.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Polynomial Metric

private lemma split_numerator (P Q : ℂ[X]) (hQ : Q.coeff 0 = 1) :
    ∃ R : ℂ[X], P = C (P.eval 0) * Q + R * X := by
  let T := P - C (P.eval 0) * Q
  have ht : T.coeff 0 = 0 := by simp [T, hQ, ← coeff_zero_eq_eval_zero]
  have he := T.X_mul_divX_add
  rw [ht, map_zero, add_zero, mul_comm] at he
  exact ⟨T.divX, by rw [he]; unfold T; ring⟩

private lemma formal_step (j : ℕ) (c : ℂ) (Q R : ℂ[X]) (hQ : Q.coeff 0 = 1) :
    PowerSeries.coeff (j + 1) (((C c * Q + R * X : ℂ[X]) : PowerSeries ℂ) *
        PowerSeries.invOfUnit (Q : PowerSeries ℂ) 1) =
      PowerSeries.coeff j ((R : PowerSeries ℂ) * PowerSeries.invOfUnit (Q : PowerSeries ℂ) 1) := by
  have hI := PowerSeries.mul_invOfUnit (Q : PowerSeries ℂ) 1
    (by rw [constantCoeff_coe, hQ]; rfl)
  rw [coe_add, add_mul, map_add, coe_mul, mul_assoc, hI, mul_one, coeff_coe, coeff_C_succ,
    zero_add, coe_mul, coe_X, mul_right_comm, PowerSeries.coeff_succ_mul_X]

private lemma quotient_diff (P Q : ℂ[X]) {r : ℝ}
    (hne : ∀ z : ℂ, ‖z‖ ≤ r → Q.eval z ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ P.eval z / Q.eval z) (closedBall 0 r) :=
  P.differentiable.differentiableOn.div Q.differentiable.differentiableOn
    (fun z hz ↦ hne z (mem_closedBall_zero_iff.mp hz))

private lemma contour_step (j : ℕ) (c : ℂ) (Q R : ℂ[X]) {r : ℝ} (hr : 0 < r)
    (hne : ∀ z : ℂ, ‖z‖ ≤ r → Q.eval z ≠ 0) :
    (∮ z in C(0, r), (C c * Q + R * X).eval z / Q.eval z / z ^ (j + 2)) =
      ∮ z in C(0, r), R.eval z / Q.eval z / z ^ (j + 1) := by
  have hn (z : ℂ) (hz : z ∈ sphere 0 r) : z ≠ 0 :=
    norm_pos_iff.mp (by rwa [mem_sphere_zero_iff_norm.mp hz])
  have hi : CircleIntegrable (fun z : ℂ ↦ c * (z ^ (j + 2))⁻¹) 0 r :=
    (continuousOn_const.mul ((continuousOn_id.pow _).inv₀
      (fun z hz ↦ pow_ne_zero _ (hn z hz)))).circleIntegrable hr.le
  have hj : CircleIntegrable (fun z : ℂ ↦ R.eval z / Q.eval z / z ^ (j + 1)) 0 r :=
    (((quotient_diff R Q hne).continuousOn.mono sphere_subset_closedBall).div
      (continuousOn_id.pow _) (fun z hz ↦ pow_ne_zero _ (hn z hz))).circleIntegrable hr.le
  have hzpow : (∮ z in C(0, r), (z ^ (j + 2))⁻¹) = 0 := by
    simpa only [sub_zero, zpow_neg, zpow_natCast] using
      (circleIntegral.integral_sub_zpow_of_ne (n := -((j + 2 : ℕ) : ℤ)) (by omega) 0 0 r)
  calc
    _ = ∮ z in C(0, r), c * (z ^ (j + 2))⁻¹ + R.eval z / Q.eval z / z ^ (j + 1) := by
      refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
      have h0 := hn z hz
      have h1 := hne z (mem_sphere_zero_iff_norm.mp hz).le
      rw [eval_add, eval_mul, eval_C, eval_mul, eval_X, pow_succ z (j + 1)]
      field_simp
    _ = _ := by rw [circleIntegral.integral_add hi hj, circleIntegral.integral_const_mul,
      hzpow, mul_zero, zero_add]

theorem quotient_coeff_integral (P Q : ℂ[X]) {r : ℝ} (hr : 0 < r) (hQ : Q.coeff 0 = 1)
    (hne : ∀ z : ℂ, ‖z‖ ≤ r → Q.eval z ≠ 0) (j : ℕ) :
    (∮ z in C(0, r), P.eval z / Q.eval z / z ^ (j + 1)) =
      2 * Real.pi * Complex.I *
      PowerSeries.coeff j ((P : PowerSeries ℂ) * PowerSeries.invOfUnit (Q : PowerSeries ℂ) 1) := by
  induction j generalizing P with
  | zero =>
    have h := (quotient_diff P Q hne).circleIntegral_sub_inv_smul (mem_ball_self hr)
    have h0 : PowerSeries.coeff 0
        ((P : PowerSeries ℂ) * PowerSeries.invOfUnit (Q : PowerSeries ℂ) 1) =
        P.eval 0 / Q.eval 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_coe,
        PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, mul_one,
        ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hQ, div_one]
    rw [h0, ← smul_eq_mul, ← h]
    refine circleIntegral.integral_congr hr.le fun z _ ↦ ?_
    simp [div_eq_mul_inv, mul_comm]
  | succ j ih =>
    obtain ⟨R, he⟩ := split_numerator P Q hQ
    rw [he, formal_step _ _ _ _ hQ, contour_step _ _ _ _ hr hne, ih R]

/-- A uniform bound on P/Q in a zero-free disk controls every formal coefficient. -/
theorem quotient_coeff_bound {P Q : ℂ[X]} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hQ : Q.coeff 0 = 1) (hne : ∀ z : ℂ, ‖z‖ ≤ r → Q.eval z ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖ ≤ r → ‖P.eval z / Q.eval z‖ ≤ C) (j : ℕ) :
    ‖PowerSeries.coeff j ((P : PowerSeries ℂ) * PowerSeries.invOfUnit (Q : PowerSeries ℂ) 1)‖ ≤
      C / r ^ j := by
  have hi : ∀ z ∈ sphere (0 : ℂ) r,
      ‖P.eval z / Q.eval z / z ^ (j + 1)‖ ≤ C / r ^ (j + 1) := by
    intro z hz
    have he := mem_sphere_zero_iff_norm.mp hz
    rw [norm_div, norm_pow, he]
    exact div_le_div₀ hC (hb z he.le) (by positivity) le_rfl
  have h := circleIntegral.norm_integral_le_of_norm_le_const hr.le hi
  rw [quotient_coeff_integral P Q hr hQ hne, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by simp, pow_succ] at h
  apply le_of_mul_le_mul_left _ Real.two_pi_pos
  exact h.trans_eq (by field_simp)

end Magnetization.Certificate.Inner
