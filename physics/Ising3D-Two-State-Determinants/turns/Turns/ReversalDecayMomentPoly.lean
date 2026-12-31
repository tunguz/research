import Turns.ReversalDecayMoment
import Mathlib.Algebra.Polynomial.Derivative

/-!
# First terms of the opposite-ray numerator at the pole

The symmetry of the squared binomial coefficients fixes the derivative
at one. Keeping the factor of two on the left makes the formula integral.
-/

noncomputable section
namespace Turns.Decay.Moment

open Polynomial Finset
open scoped PowerSeries

variable (R : Type*) [CommRing R]

theorem squared_diagonal_polynomial (m : ℕ) :
    ((1 : R⟦X⟧) - PowerSeries.X)^(2*m+1) * (PowerSeries.mk fun n ↦ (((n+m).choose m : R)^2)) =
      (↑(numerator_polynomial R m) : R⟦X⟧) := by
  rw [squared_diagonal, numerator_polynomial, ← Polynomial.coeToPowerSeries.ringHom_apply,
    map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X]

theorem weighted_choose (m : ℕ) :
    2 * (∑ i ∈ range (m+1), (m.choose i : R)^2 * i) =
      (m : R) * ((2*m).choose m : R) := by
  let f (i : ℕ) := (m.choose i : R)^2 * i
  have ha := sum_range_reflect f (m+1)
  rw [two_mul, ← numerator_at_one R m, mul_sum]
  change (∑ i ∈ range (m+1), f i) + (∑ i ∈ range (m+1), f i) = _
  conv_lhs => rhs; rw [← ha]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have h : i ≤ m := by simpa using hi
  simp only [f, Nat.add_sub_cancel, Nat.choose_symm h, Nat.cast_sub h]
  ring

theorem eval_one_numerator (m : ℕ) :
    (numerator_polynomial R m).eval 1 = ((2*m).choose m : R) := by
  simpa only [numerator_polynomial, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, one_pow, mul_one] using numerator_at_one R m

theorem derivative_one (m : ℕ) :
    2 * (derivative (numerator_polynomial R m)).eval 1 = (m : R) * ((2*m).choose m : R) := by
  simp only [numerator_polynomial, map_sum, derivative_C_mul_X_pow, eval_finsetSum,
    eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  exact weighted_choose R m

theorem reflected_zero (m : ℕ) :
    ((numerator_polynomial R m).comp (1 - X)).coeff 0 = ((2*m).choose m : R) := by
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_sub, eval_one, eval_X, sub_zero,
    eval_one_numerator]

theorem reflected_one (m : ℕ) :
    2 * ((numerator_polynomial R m).comp (1 - X)).coeff 1 =
      -(m : R) * ((2*m).choose m : R) := by
  have h := coeff_derivative ((numerator_polynomial R m).comp (1 - X)) 0
  simp only [Nat.cast_zero, zero_add, mul_one, coeff_zero_eq_eval_zero,
    derivative_comp, map_sub, Polynomial.derivative_one, derivative_X, eval_mul,
    eval_sub, eval_zero, eval_one, eval_comp, eval_X, sub_zero] at h
  rw [← h]
  linear_combination -(derivative_one R m)

end Turns.Decay.Moment
