import Ising.Shared.Foundations.Prelude

/-!
# Recovering a first derivative from the square-root coordinate

The mean value theorem for `S'(x)`, with `S(x) = T(x²)`, controls
`2 T'(r)` by a value of `S''`. At the endpoint use `S''(0) = 2 T'(0)`.
-/

open Polynomial

namespace Magnetization

/-- The factor of two persists all the way down to radius zero. -/
theorem twice_derivative_le_of_comp_sq {T : ℝ[X]} {L : ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 3 / 4 → |(T.comp (X ^ 2)).derivative.derivative.eval x| ≤ L) :
    ∀ r ∈ Set.Icc (0 : ℝ) (3 / 4), 2 * |T.derivative.eval r| ≤ L := by
  intro r hr
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
  rcases hr.1.eq_or_lt with h0 | hp
  · subst r
    have hzero := h 0 le_rfl (by norm_num)
    rw [derivative_comp, derivative_X_sq, derivative_mul, derivative_mul] at hzero
    simpa only [derivative_C, derivative_X, zero_mul, zero_add, mul_one, eval_add,
      eval_mul, eval_C, eval_X, eval_comp, eval_pow, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero] using hzero
  · let S := (T.comp (X ^ 2)).derivative
    have hx := Real.sqrt_pos_of_pos hp
    obtain ⟨c, hc, hsec⟩ := exists_hasDerivAt_eq_slope (fun x ↦ S.eval x)
      (fun x ↦ S.derivative.eval x) hx S.continuous.continuousOn (fun x _ ↦ S.hasDerivAt x)
    have hc2 := (pow_le_pow_left₀ hc.1.le hc.2.le 2).trans
      ((Real.sq_sqrt hp.le).le.trans hr.2)
    have hval : S.derivative.eval c = 2 * T.derivative.eval r := by
      rw [hsec]
      simp only [S, derivative_comp, derivative_X_sq, eval_mul, eval_C, eval_X,
        eval_comp, eval_pow, Real.sq_sqrt hp.le, mul_zero, zero_mul, sub_zero]
      rw [div_eq_iff hx.ne']
      ring
    rw [← hval]
    exact h c hc.1.le hc2

/-- A uniform bound for the second derivative in the lifted variable also
bounds the ordinary first derivative on the real interval. -/
theorem derivative_le_of_comp_sq {T : ℝ[X]} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 3 / 4 → |(T.comp (X ^ 2)).derivative.derivative.eval x| ≤ L) :
    ∀ r ∈ Set.Icc (0 : ℝ) (3 / 4), |T.derivative.eval r| ≤ L := by
  intro r hr
  linarith [twice_derivative_le_of_comp_sq h r hr]

end Magnetization
