import Turns.Decay
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Last pole, eliminating the last two residues

The coefficient hypothesis only concerns sufficiently large indices prime
to three. After removing the leading square and differentiating, the
series has finite support. Squaring and clearing the denominator gives a
polynomial degree contradiction, bypassing rational square roots.
-/

noncomputable section
namespace Turns.LastPole
open scoped Polynomial PowerSeries
variable {K : Type*} [Field K] [CharP K 3]

section Poly
open Polynomial

private def W (b γ : K) : K[X] := C b + C γ * X

omit [CharP K 3] in
private theorem wzero (b γ : K) (h : W b γ = 0) : b = 0 ∧ γ = 0 := by
  constructor
  · simpa [W] using congrArg (eval 0) h
  · simpa [W] using congrArg derivative h

private theorem numerator (b γ : K) :
    derivative ((W b γ)^2 * (1 - (X * W b γ)^2)) =
      W b γ * (C b * X * (W b γ)^2 - C γ) := by
  have h : (3 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 3
  rw [show W b γ ^ 2 * (1 - (X * W b γ) ^ 2) = W b γ ^ 2 - X^2 * W b γ ^ 4 by ring]
  rw [map_sub, derivative_pow, derivative_mul, derivative_X_pow, derivative_pow,
    show derivative (W b γ) = C γ by simp [W]]
  simp only [map_natCast, show C b = W b γ - C γ * X by simp [W]]
  norm_num
  linear_combination (C γ * W b γ - X * W b γ ^ 4 - C γ * X ^ 2 * W b γ ^ 3) * h

omit [CharP K 3] in
private theorem force_wzero (b γ : K) (Q : K[X])
    (h : Q^2 * (1 + (X * W b γ)^2)^3 =
        (W b γ * (C b * X * (W b γ)^2 - C γ))^2) : b = 0 ∧ γ = 0 := by
  by_cases hw : W b γ = 0
  · exact wzero b γ hw
  have hnum : C b * X * (W b γ)^2 - C γ ≠ 0 := by
    intro he
    have hg : γ = 0 := by simpa using (congrArg (eval 0) (sub_eq_zero.mp he)).symm
    subst γ
    rw [map_zero, sub_zero] at he
    have hb := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (pow_ne_zero _ hw))).resolve_right X_ne_zero
    exact hw (by simp [W, hb])
  have hn := pow_ne_zero 2 (mul_ne_zero hw hnum)
  rw [← h] at hn
  have hp : Q^2 ≠ 0 := left_ne_zero_of_mul hn
  have hd : (1 + (X * W b γ)^2)^3 ≠ 0 := right_ne_zero_of_mul hn
  have hdeg := congrArg natDegree h
  rw [natDegree_mul hp hd, natDegree_pow, natDegree_pow, natDegree_one_add,
    natDegree_pow, natDegree_X_mul hw, natDegree_pow] at hdeg
  have hu : (W b γ * (C b * X * (W b γ)^2 - C γ)).natDegree ≤ 1 + 3 * (W b γ).natDegree := by
    refine natDegree_mul_le.trans ?_
    have h₁ := natDegree_sub_le (C b * X * (W b γ)^2) (C γ)
    have h₂ := natDegree_mul_le (p := C b * X) (q := W b γ ^ 2)
    have h₃ := natDegree_mul_le (p := C b) (q := (X : K[X]))
    rw [natDegree_C] at h₁
    rw [natDegree_pow] at h₂
    rw [natDegree_C, natDegree_X] at h₃
    omega
  omega

end Poly

open PowerSeries

theorem tail_zero (b γ : K) (G : K⟦X⟧)
    (hG : (1 + (X * (C b + C γ * X))^2) * G^2 = 1)
    (h : ∃ N : ℕ, ∀ k ≥ N, ¬ 3 ∣ k → coeff (k+2)
      ((X * (C b + C γ * X))^2 * (1 - (X * (C b + C γ * X))^2) * G^3) = 0) :
    b = 0 ∧ γ = 0 := by
  let B := W b γ ^ 2 * (1 - (Polynomial.X * W b γ)^2)
  let F := 1 + (Polynomial.X * W b γ)^2
  have hG' : (F : K⟦X⟧) * G^2 = 1 := by simpa [F,W] using hG
  have ht : Decay.FiniteTail (derivative ((B : K⟦X⟧) * G ^ 3)) := by
    obtain ⟨N,hN⟩ := h
    refine ⟨N, fun n hn => ?_⟩
    rw [coeff_derivative, ← Nat.cast_succ]
    by_cases hk : 3 ∣ n + 1
    · rw [(CharP.cast_eq_zero_iff K 3 _).mpr hk, mul_zero]
    have he := hN (n+1) (by omega) hk
    rw [show (X * (C b + C γ * X))^2 * (1 - (X * (C b + C γ * X))^2) * G^3 =
      X^2 * ((B : K⟦X⟧) * G^3) by simp [B,W]; ring, coeff_X_pow_mul] at he
    rw [he, zero_mul]
  obtain ⟨Q,hQ⟩ := ht.polynomial
  have ha : (↑(3 : ℕ) : K⟦X⟧) = 0 := by
    rw [← map_natCast (C (R := K)), CharP.cast_eq_zero K 3, map_zero]
  rw [Derivation.leibniz, derivative_pow, ha, zero_mul, zero_mul, smul_zero, zero_add,
    smul_eq_mul, derivative_coe] at hQ
  apply force_wzero b γ Q
  rw [← numerator]
  change Q^2 * F^3 = (Polynomial.derivative B)^2
  apply Polynomial.coe_inj.mp
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_pow, ← hQ]
  calc
    _ = ((F : K⟦X⟧) * G ^ 2) ^ 3 * (Polynomial.derivative B : K⟦X⟧)^2 := by ring
    _ = _ := by rw [hG', one_pow, one_mul]

end Turns.LastPole
