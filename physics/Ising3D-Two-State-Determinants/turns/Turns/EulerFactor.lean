import Mathlib.RingTheory.PowerSeries.Derivative

/-! # The logarithmic derivative of a single Euler factor -/

namespace Turns.Euler

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The negative logarithmic derivative, multiplied by `X`, of `1 - a X^d`. -/
noncomputable def factorGhost (d : ℕ) (a : R) : PowerSeries R :=
  mk fun n => if d ∣ n ∧ n ≠ 0 then (d : R) * a ^ (n / d) else 0

theorem coeff_factorGhost (d : ℕ) (a : R) (n : ℕ) :
    coeff n (factorGhost d a) = if d ∣ n ∧ n ≠ 0 then (d : R) * a ^ (n / d) else 0 :=
  coeff_mk _ _

/-- Clearing the Euler factor gives a derivative identity with no division
in the coefficient ring. -/
theorem factorGhost_mul (d : ℕ) (hd : 0 < d) (a : R) :
    -(factorGhost d a) * (1 - C a * X ^ d) = X * derivative (1 - C a * X ^ d) := by
  rw [map_sub, derivative_one, zero_sub, derivative_C_mul_X_pow, mul_neg, neg_mul,
    neg_inj, mul_comm X, mul_assoc (C _), ← pow_succ, Nat.sub_add_cancel hd,
    mul_sub, mul_one, ← mul_assoc]
  ext n
  rw [map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_C_mul_X_pow,
    coeff_factorGhost, coeff_factorGhost]
  rcases lt_trichotomy n d with hlt | rfl | hgt
  · have h : ¬(d ∣ n ∧ n ≠ 0) :=
      fun hn => hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.2) hn.1)
    simp [h, hlt.not_ge, hlt.ne]
  · simp [hd.ne', Nat.div_self hd, mul_comm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt.le
    have hk : k ≠ 0 := by omega
    rw [ite_eq_left hgt.le, ite_eq_right hgt.ne', Nat.add_sub_cancel,
      Nat.add_div_right _ hd, pow_succ]
    simp only [← Nat.dvd_add_iff_left (dvd_refl d)]
    by_cases h : d ∣ k <;> simp [h, hk, mul_assoc]

end Turns.Euler
