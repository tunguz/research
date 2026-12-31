import Magnetization.LinearError
import Magnetization.AngularLog
import Magnetization.Entropy
import Magnetization.Chord
import Magnetization.SquareDerivative

/-!
# A second-order remainder on the coefficient circle

Writing `S(w) = T(w²)` avoids a singular angular estimate at small radius.
We apply the mean value bound twice on a chord in the w-plane. Both the
modulus and the distortion factor are maximal at the complex endpoint.
-/

open Polynomial

noncomputable section

namespace Magnetization

private theorem linearRemainder_aeval (P : ℝ[X]) (x : ℝ) (w : ℂ) :
    aeval w (linearRemainder P x) =
      aeval w P - (↑(P.eval x) : ℂ) - (↑(P.derivative.eval x) : ℂ) * (w - x) := by
  simp only [linearRemainder, smul_eq_C_mul, map_sub, map_mul, aeval_C, aeval_X]
  rfl

private theorem aeval_at_real (P : ℝ[X]) (x : ℝ) :
    aeval (x : ℂ) P = (↑(P.eval x) : ℂ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval (R := ℝ) (A := ℂ) x P

/-- A second-order bound for an arbitrary real polynomial on a complex chord. -/
theorem chord_taylor_bound {P : ℝ[X]} {x L : ℝ} {w : ℂ} (hL : 0 ≤ L)
    (hh : ∀ z ∈ segment ℝ (x : ℂ) w, ‖aeval z P.derivative.derivative‖ ≤ L) :
    ‖aeval w (linearRemainder P x)‖ ≤ L * ‖w - x‖ ^ 2 := by
  have hs : Convex ℝ (segment ℝ (x : ℂ) w) := convex_segment _ _
  have h1 : ∀ z ∈ segment ℝ (x : ℂ) w,
      ‖aeval z (linearRemainder P x).derivative‖ ≤ L * ‖w - x‖ := by
    intro z hz
    have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ P.derivative.hasDerivWithinAt_aeval u _) hh (left_mem_segment ..) hz
    rw [aeval_at_real] at h
    simp only [linearRemainder, smul_eq_C_mul, map_sub, derivative_C, derivative_mul,
      derivative_X, sub_zero, zero_mul, mul_one, zero_add, aeval_C]
    exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hL)
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (linearRemainder P x).hasDerivWithinAt_aeval u _) h1
    (left_mem_segment ..) (right_mem_segment ..)
  have he : aeval (x : ℂ) (linearRemainder P x) = 0 := by
    rw [linearRemainder_aeval, aeval_at_real, sub_self, sub_self, mul_zero, sub_zero]
  rwa [he, sub_zero, mul_assoc, ← sq] at h

/-- The first-order correction arising from changing variables is itself
quadratic in the chord length. -/
private theorem square_remainder (T : ℝ[X]) (x : ℝ) (w : ℂ) :
    aeval (w^2) (linearRemainder T (x^2)) =
      aeval w (linearRemainder (T.comp (X^2)) x) - (↑(T.derivative.eval (x^2)) : ℂ) * (w - x)^2 := by
  rw [linearRemainder_aeval, linearRemainder_aeval, aeval_comp, aeval_X_pow, eval_comp,
    eval_pow, eval_X, derivative_comp, derivative_X_sq, eval_mul, eval_comp, eval_pow,
    eval_X, eval_mul, eval_C, eval_X]
  push_cast
  ring

private theorem half_chord_sq {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    ‖circleMap 0 x (θ / 2) - (x : ℂ)‖^2 ≤ x^2 * θ^2 / 4 := by
  have h : ‖circleMap 0 x (θ / 2) - (x : ℂ)‖ ≤ x * ‖θ / 2‖ := by
    rw [circleMap_zero, mul_comm _ Complex.I,
      show ∀ u : ℂ, (x : ℂ) * u - x = (x : ℂ) * (u - 1) from fun u ↦ by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le hx
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
  ring

/-- The scale factor L includes the multiplier a², the scale imbalance and
the response. The entropy factor is written separately. -/
structure TaylorBounds (T : ℝ[X]) (n a L : ℝ) : Prop where
  real_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (3/4),
    |T.derivative.eval x| ≤ L * Real.exp (-0.999 * n * entropy (a/n))
  complex_deriv : ∀ z : ℂ, ‖z‖^2 ≤ 3 / 4 →
    ‖aeval z (T.comp (X^2)).derivative.derivative‖ ≤ L * Real.exp
      (0.995 * a * (2 * Real.arcosh (Real.sqrt (‖1 - z^2‖ / (1 - ‖z‖^2)))) -
      0.999 * n * entropy (a/n))

/-- On the real diameter the growth exponent vanishes. Evenness then gives
the real derivative estimate, including at the origin. -/
theorem TaylorBounds.of_complex {T : ℝ[X]} {n a L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z : ℂ, ‖z‖^2 ≤ 3 / 4 →
      ‖aeval z (T.comp (X^2)).derivative.derivative‖ ≤ L * Real.exp
        (0.995 * a * (2 * Real.arcosh (Real.sqrt (‖1 - z^2‖ / (1 - ‖z‖^2)))) -
        0.999 * n * entropy (a/n))) :
    TaylorBounds T n a L := by
  refine ⟨derivative_le_of_comp_sq (by positivity) ?_, h⟩
  intro x _ hx2
  have h' := h (x : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact hx2)
  have hpos : 0 < 1 - x^2 := by linarith
  have he : ‖(1 : ℂ) - (x : ℂ)^2‖ = 1 - x^2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_self hpos.ne', Real.sqrt_one,
    Real.arcosh_zero, mul_zero, mul_zero, zero_sub, ← neg_mul, ← neg_mul,
    aeval_at_real, Complex.norm_real, Real.norm_eq_abs] at h'
  exact h'

set_option maxHeartbeats 500000 in
/-- The Taylor remainder carries the extra factor `r` even at small radius.
This compensates for the greater angular width of the Cauchy kernel. -/
theorem TaylorBounds.angular {T : ℝ[X]} {n a L r : ℝ}
    (h : TaylorBounds T n a L) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ 3/4) (θ : ℝ) :
    ‖aeval (circleMap 0 r θ) (linearRemainder T r)‖ ≤ L * r * θ^2 *
      Real.exp (0.995 * a * (2 * Real.arcosh (Real.sqrt (diskRatio r θ))) -
        0.999 * n * entropy (a/n)) := by
  let x := Real.sqrt r
  let w := circleMap 0 x (θ / 2)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = r := Real.sq_sqrt hr
  have hx1 : x < 1 := by nlinarith
  have hw : ‖w‖ = x := (norm_circleMap_zero _ _).trans (abs_of_nonneg hx)
  have hw2 : w^2 = circleMap 0 r θ := by
    unfold w
    rw [circleMap_zero_pow, hx2, Nat.cast_ofNat, show 2 * (θ / 2) = θ by ring]
  let D := diskRatio r θ
  have hD : 1 ≤ D := one_le_diskRatio hr (by linarith) θ
  let E := Real.exp (0.995 * a * (2 * Real.arcosh (Real.sqrt D)) -
    0.999 * n * entropy (a/n))
  have hE : 0 < E := Real.exp_pos _
  have hreal : |T.derivative.eval r| ≤ L * E := by
    have hG := Real.arcosh_nonneg
      (show 1 ≤ Real.sqrt D by simpa using Real.sqrt_le_sqrt hD)
    refine (h.real_deriv r ⟨hr,hr'⟩).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hL)
    linarith only [show 0 ≤ 0.995 * a * (2 * Real.arcosh (Real.sqrt D)) by positivity]
  have hcomplex : ∀ z ∈ segment ℝ (x : ℂ) w,
      ‖aeval z (T.comp (X^2)).derivative.derivative‖ ≤ L * E := by
    intro z hz
    obtain ⟨hzx, hDle⟩ := chord_ratio_le hx hx1 hw hz
    have hz2 : ‖z‖^2 ≤ 3 / 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) hzx 2).trans (hx2.trans_le hr')
    have hDle' : ‖1 - z^2‖ / (1 - ‖z‖^2) ≤ D := by
      rw [hw2, circleMap_zero, hx2] at hDle
      exact hDle
    have hpos : 0 < ‖1 - z^2‖ / (1 - ‖z‖^2) := by
      have hnorm := norm_sub_norm_le (1 : ℂ) (z^2)
      rw [norm_one, norm_pow] at hnorm
      exact div_pos (by linarith) (by linarith)
    have hDpos := hpos.trans_le hDle'
    have hmon := (Real.arcosh_le_arcosh (Real.sqrt_pos.mpr hpos)
      (Real.sqrt_pos.mpr hDpos)).mpr (Real.sqrt_le_sqrt hDle')
    refine (h.complex_deriv z hz2).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hL)
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmon (show (0 : ℝ) ≤ 2 by norm_num))
      (show 0 ≤ 0.995 * a by positivity)) le_rfl
  have hs := chord_taylor_bound (mul_nonneg hL hE.le) hcomplex
  have hc : ‖w - x‖^2 ≤ r * θ^2 / 4 := by
    have := half_chord_sq hx θ
    rwa [hx2] at this
  have he : aeval (circleMap 0 r θ) (linearRemainder T r) =
      aeval w (linearRemainder (T.comp (X^2)) x) -
        (↑(T.derivative.eval r) : ℂ) * (w - x)^2 := by
    rw [← hw2, ← hx2, square_remainder]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  refine (add_le_add hs (mul_le_mul_of_nonneg_right hreal (sq_nonneg _))).trans ?_
  change _ ≤ L * r * θ^2 * E
  have hc' : ‖w - x‖^2 ≤ r * θ^2 / 2 := by linarith [sq_nonneg ‖w - x‖]
  linarith only [mul_le_mul_of_nonneg_left hc' (show 0 ≤ L * E by positivity)]

end Magnetization
