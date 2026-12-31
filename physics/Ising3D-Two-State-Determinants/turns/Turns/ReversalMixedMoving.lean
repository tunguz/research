import Turns.ReversalMixedJetCalc
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The moving principal coefficient at the mixed pole

After the change of center, the desired principal coefficient is the
linear coefficient of a unit-denominator series. The elimination below
takes B times its order-one equation minus (1-B) times its order-zero
equation. No division is needed in this step.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit

section Ring
variable {k : Type*} [CommRing k]

def dden (B : k) := (1+B)^4 * B^3

def dnum (B P Q : k) :=
  let r := B*((1+B)*(P-Q)-2)
  let s := -(1+B)*B*P-(1+B)*Q-(1-3*B)
  (1+B)*r^2 - 2*B*r*s

theorem dclosed (x y : k) :
    dnum 1 (2+y) (1+x) = dden 1 * ((1+y)*(y-x)) := by
  unfold dnum dden
  ring

private theorem eliminate (B c r s l m : k)
    (h₀ : l*c*(2*B)^2 = -r^2)
    (h₁ : m*c*(2*B)^2 + 4*B*(1-B)*(l*c) = 2*r^2 - 2*r*s) :
    c * B^3 * (4*m) = (1+B)*r^2 - 2*B*r*s := by
  linear_combination B*h₁ - (1-B)*h₀

open PowerSeries

private theorem cleared (B c : k) (L H : k⟦X⟧)
    (h : L * C c * (C (2*B) + C (1-B)*X)^2 = -(1-X)^2 * H^2) :
    c * B^3 * (4 * coeff 1 L) =
      (1+B)*(constantCoeff H)^2 - 2*B*constantCoeff H*coeff 1 H := by
  apply eliminate B c _ _ (constantCoeff L)
  · have h₀ := congrArg constantCoeff h
    simpa using h₀
  · have h₁ := congrArg (coeff 1) h
    simp only [pow_two, coeff_one_mul, map_mul, map_neg, map_sub, map_add, map_one,
      constantCoeff_X, constantCoeff_C, coeff_X, coeff_C, coeff_one, ite_true,
      Nat.one_ne_zero, ite_false] at h₁
    linear_combination h₁

theorem dformula (B P Q : k) (L : k⟦X⟧)
    (h : L * C ((1+B)^4) * (C (2*B) + C (1-B)*X)^2 =
      -(1-X)^2 * (C ((1+B)*B*P)*(1-X) - C ((1+B)*Q)*(C B+X) -
        (1-X)*(C (2*B)+C (1-B)*X))^2) :
    dden B * (4 * coeff 1 L) = dnum B P Q := by
  have he := cleared B ((1+B)^4) L _ h
  simp only [coeff_one_mul, map_mul, map_sub, map_add, map_one, constantCoeff_X,
    constantCoeff_C, coeff_X, coeff_C, coeff_one, ite_true, Nat.one_ne_zero, ite_false] at he
  rw [dden, he]
  unfold dnum
  ring

end Ring

open Polynomial

theorem dseed {k : Type*} [Field k] [CharP k 3] :
    X^3 ∣ dnum (1+X) (2:k[X]) (1+(2*X-X^2)) := by
  let B : k[X] := 1+X
  let Q : k[X] := 1+(2*X-X^2)
  have hr : X^3 ∣ B*((1+B)*(2-Q)-2) := by
    rw [show B*((1+B)*(2-Q)-2) = -B*((1+B)*Q-2*B) by ring]
    exact dvd_mul_of_dvd_right moving_seed _
  unfold dnum
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hr (by decide : 2 ≠ 0)) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr _) _)

end Turns.ReversalMixed.Implicit
