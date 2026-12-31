import Turns.ReversalMixedJacobian
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Local calculations at the mixed pole

The sign of the first derivative and the order of the residual scalar
equation are computed here before using the separated-ring arguments.
-/
namespace Turns.ReversalMixed

section Square
variable {R : Type*} [CommRing R]

/-- The quadratic part of the determinant logarithm, after clearing
the square of the common denominator. -/
theorem mixed_square (M B Y p E q : R) :
    let U := 1-M*Y
    let f := 1-(M-B)*Y
    let g := 1-(M+B)*Y
    let r₀ := f*g
    let r₁ := Y*p*U-q*B*Y^2-E*Y^2*f
    let r₂ := Y^2*(p^2-q^2)-2*E*Y^3*(p+q)
    r₂*r₀-r₁^2 = -Y^2*(B*Y*p-U*q-E*Y*f)^2 := by
  dsimp
  ring

lemma order_substitution (B Q : R) (hq : (1+B)*Q = 2*B) :
    (1+B)*(-4*B^3*(2*B-1-Q)) = -4*B^3*(B-1)*(2*B+1) := by
  linear_combination 4*B^3*hq

lemma simple_root_solution (B Y Q : R) (hy : (1+B)*Y = 1) (hq : (1+B)*Q = 2*B) :
    (1+B)*(B*Y*2-(1-Y)*Q-Y*(1-(1-B)*Y)) = 0 := by
  linear_combination ((1-B)*Y + 2*B)*hy + (Y-1)*hq

end Square

open PowerSeries

section Initial
variable {k : Type*} [Field k]

/-- Put u = 1-2Y, so that 2Y = 1-u. At B = 1 and P = 2 the
scaled first principal coefficient has slope -1/4 in Q. -/
lemma moving_first (Q : k) :
    let Y : PowerSeries k := 1-X
    coeff 1 (-Y^2*(Y-(2-Y)*C Q)^2) = 4*(1-Q) := by
  dsimp
  rw [neg_mul, map_neg, coeff_one_mul, coeff_one_pow, coeff_one_pow]
  have h2 : coeff 1 (2 : PowerSeries k) = 0 := by
    rw [← map_ofNat (C (R := k)) 2]; simp
  simp only [h2, map_sub, map_one, map_mul, map_pow, map_ofNat, constantCoeff_X,
    constantCoeff_C, coeff_one_mul, coeff_X, coeff_C, coeff_one, ite_true,
    Nat.cast_ofNat, sub_zero, Nat.reduceSub, pow_one]
  norm_num
  ring

variable [CharP k 3]

lemma unit_two : (2 : k) ≠ 0 := by
  simpa using (CharP.cast_eq_zero_iff k 3 2).not.mpr (by decide)

lemma char_three : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3

/-- Reduction of L₂/ρ in X = B-1, with 1+B cleared. -/
def LeadingEquation (f : PowerSeries k) : Prop :=
  (1+(1+X))*f = -4*(1+X)^3*X*(2*(1+X)+1)

theorem quadratic_order {f : PowerSeries k} (h : LeadingEquation f) :
    coeff 0 f = 0 ∧ coeff 1 f = 0 ∧ coeff 2 f ≠ 0 := by
  have hchar := congrArg (C (R := k)) (char_three (k := k))
  rw [map_ofNat, map_zero] at hchar
  have he : C (2:k) * f + f*X^1 = C (-8:k) * (1+X)^3 * X^2 := by
    rw [map_ofNat, map_neg, map_ofNat]
    unfold LeadingEquation at h
    linear_combination h - (4*(1+X)^3*X)*hchar
  have h0 : coeff 0 f = 0 := by
    have h0 := congrArg constantCoeff he
    simp only [map_add, map_mul, map_pow, constantCoeff_C, constantCoeff_X,
      pow_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    rw [coeff_zero_eq_constantCoeff]
    exact (mul_eq_zero.mp h0).resolve_left unit_two
  have h1 : coeff 1 f = 0 := by
    have h1 := congrArg (coeff 1) he
    rw [map_add, coeff_C_mul, coeff_mul_X_pow f 1 0, h0, add_zero,
      coeff_mul_X_pow', ite_eq_right (by decide), mul_eq_zero] at h1
    exact h1.resolve_left unit_two
  refine ⟨h0,h1,?_⟩
  intro h2
  have ht := congrArg (coeff 2) he
  rw [map_add, coeff_C_mul, coeff_mul_X_pow f 1 1, h1, h2, mul_zero, add_zero,
    coeff_mul_X_pow _ 2 0, coeff_zero_eq_constantCoeff] at ht
  simp only [map_mul, map_add, map_pow, constantCoeff_C, map_one, constantCoeff_X,
    add_zero, one_pow, mul_one] at ht
  have h8 : (8 : k) = 0 := by linear_combination ht
  exact unit_two (k := k) (by linear_combination h8 - 2*char_three (k := k))

end Initial
end Turns.ReversalMixed
