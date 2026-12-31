import Magnetization.Extraction
import Magnetization.AngularLog

/-!
# The Cauchy bound for an ordinary entry

To identify the contour integral of `P(z) / (1-z) ^ n` with the formal
coefficient, peel off a constant and divide by `X` on both sides.
This avoids exchanging a Taylor series with an integral.
-/

open Polynomial Metric
noncomputable section
namespace Magnetization

private def quotientFn (n : ℕ) (P : ℝ[X]) (z : ℂ) : ℂ :=
  aeval z P / (1 - z) ^ n

private lemma one_sub_ne {r : ℝ} (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    1 - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hz
  exact hr1.not_ge hz

private lemma quotientFn_diff (n : ℕ) (P : ℝ[X]) {r : ℝ} (hr1 : r < 1) :
    DifferentiableOn ℂ (quotientFn n P) (closedBall 0 r) := by
  exact P.differentiable_aeval.differentiableOn.div
    (((differentiable_const (1 : ℂ)).sub differentiable_id).pow n).differentiableOn
    (fun _ hz => pow_ne_zero _ (one_sub_ne hr1 (mem_closedBall_zero_iff.mp hz)))

private lemma circle_nonzero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ sphere 0 r) :
    z ≠ 0 := norm_pos_iff.mp (by rwa [mem_sphere_zero_iff_norm.mp hz])

private lemma split_numerator (n : ℕ) (P : ℝ[X]) :
    ∃ Q : ℝ[X], P = (1 - X) ^ n * C (P.eval 0) + Q * X := by
  let R := P - (1 - X) ^ n * C (P.eval 0)
  have hr : R.coeff 0 = 0 := by simp [R, coeff_zero_eq_eval_zero]
  have he := R.X_mul_divX_add
  rw [hr, map_zero, add_zero, mul_comm] at he
  exact ⟨R.divX, by rw [he]; unfold R; ring⟩

private lemma coeff_step (n k : ℕ) (c : ℝ) (Q : ℝ[X]) :
    PowerSeries.coeff (k + 1) ((PowerSeries.invOneSubPow ℝ n).val *
        (((1 - X) ^ n * C c + Q * X : ℝ[X]) : PowerSeries ℝ)) =
      PowerSeries.coeff k ((PowerSeries.invOneSubPow ℝ n).val * (Q : PowerSeries ℝ)) := by
  rw [coe_add, mul_add, map_add, coe_mul, coe_pow, coe_sub, coe_one, coe_X, ← mul_assoc,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ n, Units.val_inv, one_mul, coeff_coe,
    coeff_C_succ, zero_add, coe_mul, coe_X, ← mul_assoc, PowerSeries.coeff_succ_mul_X]

private lemma contour_step (n k : ℕ) (c : ℝ) (Q : ℝ[X]) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    (∮ z in C(0, r), quotientFn n ((1 - X) ^ n * C c + Q * X) z / z ^ (k + 2)) =
      ∮ z in C(0, r), quotientFn n Q z / z ^ (k + 1) := by
  have hi : CircleIntegrable (fun z : ℂ => (c : ℂ) * (z ^ (k + 2))⁻¹) 0 r := by
    exact (continuousOn_const.mul ((continuousOn_id.pow _).inv₀
      (fun z hz => pow_ne_zero _ (circle_nonzero hr hz)))).circleIntegrable hr.le
  have hj : CircleIntegrable (fun z : ℂ => quotientFn n Q z / z ^ (k + 1)) 0 r :=
    (((quotientFn_diff n Q hr1).continuousOn.mono sphere_subset_closedBall).div
      (continuousOn_id.pow _) (fun z hz => pow_ne_zero _ (circle_nonzero hr hz))).circleIntegrable hr.le
  have hzpow : (∮ z in C(0, r), (z ^ (k + 2))⁻¹) = 0 := by
    simpa only [sub_zero, zpow_neg, zpow_natCast] using
      (circleIntegral.integral_sub_zpow_of_ne (n := -((k + 2 : ℕ) : ℤ)) (by omega) 0 0 r)
  calc
    _ = ∮ z in C(0, r), (c : ℂ) * (z ^ (k + 2))⁻¹ + quotientFn n Q z / z ^ (k + 1) := by
      refine circleIntegral.integral_congr hr.le fun z hz => ?_
      have h0 := circle_nonzero hr hz
      have h1 := one_sub_ne hr1 (mem_sphere_zero_iff_norm.mp hz).le
      simp only [quotientFn, map_add, map_mul, map_pow, map_sub, map_one, aeval_X, aeval_C,
        Complex.coe_algebraMap]
      rw [pow_succ z (k + 1)]
      field_simp
    _ = _ := by rw [circleIntegral.integral_add hi hj, circleIntegral.integral_const_mul,
      hzpow, mul_zero, zero_add]

/-- Cauchy's coefficient formula on an arbitrary subunit circle. -/
theorem cauchy_identity (n k : ℕ) (P : ℝ[X]) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∮ z in C(0, r), (aeval z P / (1 - z) ^ n) / z ^ (k + 1)) =
      2 * Real.pi * Complex.I *
      (PowerSeries.coeff k ((PowerSeries.invOneSubPow ℝ n).val * (P : PowerSeries ℝ)) : ℝ) := by
  change (∮ z in C(0, r), quotientFn n P z / z ^ (k + 1)) = _
  induction k generalizing P with
  | zero =>
    have h := (quotientFn_diff n P hr1).circleIntegral_sub_inv_smul (mem_ball_self hr)
    have he := extract_zero n P
    rw [extract_apply, Nat.choose_zero_right, Nat.cast_one, div_one] at he
    have hq : quotientFn n P 0 = ((P.eval 0 : ℝ) : ℂ) := by
      simp [quotientFn, ← eval_map_algebraMap, ← coeff_zero_eq_eval_zero]
    rw [he, ← hq, ← smul_eq_mul, ← h]
    refine circleIntegral.integral_congr hr.le fun z _ => ?_
    simp [div_eq_mul_inv, mul_comm]
  | succ k ih =>
    obtain ⟨Q,hQ⟩ := split_numerator n P
    rw [hQ, coeff_step, contour_step n k _ Q hr hr1, ih Q]

private lemma circle_norm_le (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) :
    ‖∮ z in C(0, r), f z‖ ≤ ∫ θ in -Real.pi..Real.pi, r * ‖f (circleMap 0 r θ)‖ := by
  have hp : Function.Periodic (fun θ => r * ‖f (circleMap 0 r θ)‖) (2 * Real.pi) :=
    (periodic_circleMap 0 r).comp (fun z => r * ‖f z‖)
  have he := hp.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at he
  rw [← he, circleIntegral]
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
  simp only [deriv_circleMap, norm_smul, norm_mul, Complex.norm_I, mul_one,
    norm_circleMap_zero, abs_of_pos hr]

private lemma kernel_weight (n k : ℕ) (P : ℝ[X]) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (θ : ℝ) :
    r ^ k * (1 - r) ^ n * (r * ‖(aeval (circleMap 0 r θ) P / (1 - circleMap 0 r θ) ^ n) /
      circleMap 0 r θ ^ (k + 1)‖) =
    Real.exp (-(n : ℝ) * Real.log (diskRatio r θ)) * ‖aeval (circleMap 0 r θ) P‖ := by
  have hpos := zero_lt_one.trans_le (one_le_diskRatio hr.le hr1 θ)
  rw [norm_div, norm_div, norm_pow, norm_pow, norm_circleMap_zero, abs_of_pos hr, neg_mul,
    Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hpos, diskRatio, ← circleMap_zero, div_pow,
    inv_div, pow_succ]
  have hz := one_sub_ne hr1 (le_of_eq ((norm_circleMap_zero r θ).trans (abs_of_pos hr)))
  have h := norm_pos_iff.mpr hz
  field_simp

/-- The normalized Cauchy estimate of Section 4, for every radius in `(0,1)`. -/
theorem cauchy_bound {n : ℕ} (hn : 0 < n) (k : ℕ) (P : ℝ[X]) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    |extract n k P| ≤ (∫ θ in -Real.pi..Real.pi,
      Real.exp (-(n : ℝ) * Real.log (diskRatio r θ)) * ‖aeval (circleMap 0 r θ) P‖) /
      (2 * Real.pi * ((n + k - 1).choose k : ℝ) * r ^ k * (1 - r) ^ n) := by
  have hd : 0 < ((n + k - 1).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h := circle_norm_le (fun z : ℂ => (aeval z P / (1 - z) ^ n) / z ^ (k + 1)) hr
  rw [cauchy_identity n k P hr hr1, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = (2 : ℝ) by simp] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ r ^ k * (1 - r) ^ n by positivity)
  rw [← intervalIntegral.integral_const_mul] at h'
  simp_rw [kernel_weight n k P hr hr1] at h'
  rw [extract_apply, abs_div, abs_of_pos hd, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h'
  field_simp

end Magnetization
