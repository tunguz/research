import Turns.CircuitPressure
import Turns.CircuitDenominator

/-!
# Euler derivative of the rational power of the pressure unit

The binomial coefficient recurrence gives the formal differential equation
for `(1 + X)^r`, including negative and nonintegral rational exponents.
Substitution and the chain rule identify the resulting ghost coefficients
with the pressure sequence multiplied by `r`.
-/

namespace Turns.Circuit

open PowerSeries

/-- The generalized binomial recurrence after clearing the factor `n + 1`. -/
theorem binom_recurrence (r : ℚ) (n : ℕ) :
    binom r (n + 1) * (n + 1 : ℚ) = (r - n) * binom r n := by
  rw [binom, binom, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

/-- The binomial series solves `(1 + X) B' = r B`. -/
theorem binomial_derivative (r : ℚ) :
    (1 + (X : PowerSeries ℚ)) * derivative (PowerSeries.binomialSeries ℚ r) = C r * PowerSeries.binomialSeries ℚ r := by
  ext n
  rw [add_mul, one_mul, map_add, Ising3D.coeff_X_mul_derivative, coeff_derivative,
    coeff_C_mul, coeff_binomialSeries_eq_binom, coeff_binomialSeries_eq_binom, binom_recurrence]
  ring

/-- Chain rule after substituting an arbitrary series of constant term zero. -/
theorem unitPower_derivative (r : ℚ) {F : PowerSeries ℚ} (hF : constantCoeff F = 0) :
    (1 + F) * derivative (unitPower r F) = C r * unitPower r F * derivative F := by
  have hs := HasSubst.of_constantCoeff_zero' hF
  have h := congrArg (fun G : PowerSeries ℚ => G.subst F) (binomial_derivative r)
  have h₁ : (1 : PowerSeries ℚ).subst F = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C, map_one, map_one]
  rw [subst_mul hs, subst_add hs, h₁, subst_X hs, subst_mul hs, subst_C] at h
  rw [unitPower, derivative_subst hs, ← mul_assoc, h]
  rfl

/-- The derivative of the pressure unit minus one. -/
theorem unitTail_derivative :
    derivative unitTail = (1 + unitTail) * derivative Pressure.series := by
  have h₀ : constantCoeff Pressure.series = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Pressure.coeff_zero
  rw [unitTail, map_sub, derivative_one, sub_zero, derivative_subst
    (HasSubst.of_constantCoeff_zero' h₀), derivative_exp, add_sub_cancel]

/-- Raising the unit to the rational exponent `r` multiplies its logarithmic
derivative by `r`. -/
theorem unitPower_euler (r : ℚ) :
    let A := unitPower r unitTail
    PowerSeries.mk (fun n => r * (Pressure.V n : ℚ)) * A = X * derivative A := by
  dsimp only
  have hV : PowerSeries.mk (fun n => r * (Pressure.V n : ℚ)) =
      C r * (X * derivative Pressure.series) := by
    ext n
    rw [coeff_mk, coeff_C_mul, Ising3D.coeff_X_mul_derivative, Pressure.V_cast]
    rfl
  have hne : 1 + unitTail ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    rw [map_add, map_one, unitTail_constant, add_zero, map_zero] at hc
    exact one_ne_zero hc
  apply mul_left_cancel₀ hne
  rw [hV, mul_left_comm (1 + unitTail) X, unitPower_derivative r unitTail_constant,
    unitTail_derivative]
  ac_rfl

end Turns.Circuit
