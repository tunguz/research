import Turns.PressureEuler
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Nonnegativity of the optimal scale

Along the indices `4 * p ^ j` the pressure logarithmic derivative has fixed
order at every prime. Integrality of its rescaled rational multiple therefore
excludes a negative scale.
-/

namespace Turns.Circuit

open Pressure

/-- The first dyadic congruence already holds modulo eight, since all
indices in this sequence are divisible by four. -/
theorem V_two (j : ℕ) :
    (4 : ℤ) ∣ V (4 * 2 ^ j) ∧ ¬(8 : ℤ) ∣ V (4 * 2 ^ j) := by
  induction j with
  | zero => rw [pow_zero, mul_one, V_four]; decide
  | succ j ih =>
    let n := 4 * 2 ^ j
    have hn : 0 < n := Nat.mul_pos (by decide) (pow_pos (by decide) _)
    have hv : 2 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (dvd_mul_right 4 _)
    have h8 : (8 : ℤ) ∣ V (2 * n) - V n :=
      dvd_trans (pow_dvd_pow 2 (show 3 ≤ n.factorization 2 + 1 by omega))
        (V_congruence Nat.prime_two n hn)
    rw [show 4 * 2 ^ (j + 1) = 2 * n by unfold n; rw [pow_succ']; ring]
    change (4 : ℤ) ∣ V n ∧ ¬(8 : ℤ) ∣ V n at ih
    omega

/-- For primes other than two and three the initial value 12 is a unit,
and the Euler congruences preserve its nonzero residue. -/
theorem V_prime_unit {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (j : ℕ) :
    ¬(p : ℤ) ∣ V (4 * p ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero, mul_one, V_four]
    change ¬(p : ℤ) ∣ ((↑(2 * 2 * 3 : ℕ)) : ℤ)
    rw [Int.natCast_dvd_natCast, hp.dvd_mul, hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_two, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
    simp [h2, h3]
  | succ j ih =>
    let n := 4 * p ^ j
    have hn : 0 < n := Nat.mul_pos (by decide) (pow_pos hp.pos _)
    have h : (p : ℤ) ∣ V (p * n) - V n :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) (V_congruence hp n hn)
    rw [show 4 * p ^ (j + 1) = p * n by unfold n; rw [pow_succ']; ring]
    exact fun hd => ih ((dvd_sub_right hd).mp h)

variable {p : ℕ} [hp : Fact p.Prime]

private theorem exact_order {a : ℤ} {k : ℕ} (h₁ : (p : ℤ) ^ k ∣ a)
    (h₂ : ¬(p : ℤ) ^ (k + 1) ∣ a) : a ≠ 0 ∧ padicValInt p a = k := by
  rw [padicValInt_dvd_iff] at h₁ h₂
  omega

/-- Exact orders of the logarithmic derivative along each prime tower. -/
theorem V_order (p : ℕ) [hp' : Fact p.Prime] (j : ℕ) :
    V (4 * p ^ j) ≠ 0 ∧
    padicValInt p (V (4 * p ^ j)) = if p = 2 then 2 else if p = 3 then 1 else 0 := by
  by_cases h2 : p = 2
  · subst p
    rw [ite_eq_left rfl]
    exact exact_order (V_two j).1 (V_two j).2
  rw [ite_eq_right h2]
  by_cases h3 : p = 3
  · subst p
    rw [ite_eq_left rfl]
    exact exact_order (V_three j).1 (V_three j).2
  rw [ite_eq_right h3]
  exact exact_order (by simp) (by simpa using V_prime_unit hp'.out h2 h3 j)

/-- Integrality of all coefficients `r Vₙ` after a scale of order β implies
β is nonnegative. The proof uses only the subsequence `n = 4 * p^j`. -/
theorem scale_nonneg {β : ℚ} {r : ℚ} (hr : r ≠ 0)
    (h : ∀ n : ℕ, r * (V n : ℚ) ≠ 0 →
      0 ≤ (padicValRat p (r * (V n : ℚ)) : ℚ) + n * β) : 0 ≤ β := by
  by_contra! hβ
  let k : ℕ := if p = 2 then 2 else if p = 3 then 1 else 0
  let C : ℚ := ↑(padicValRat p r + (k : ℤ))
  obtain ⟨j, hj⟩ := exists_nat_gt (C / -β)
  let n := 4 * p ^ j
  have hjn : j < n := calc
    j < 2 ^ j := Nat.lt_two_pow_self
    _ ≤ p ^ j := Nat.pow_le_pow_left hp.out.two_le j
    _ ≤ n := Nat.le_mul_of_pos_left _ (by decide)
  have hlt := (div_lt_iff₀ (neg_pos.mpr hβ)).mp (hj.trans (Nat.cast_lt.mpr hjn))
  obtain ⟨hne, hval⟩ := V_order p j
  have hn : (V n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne
  have hle := h n (mul_ne_zero hr hn)
  change padicValInt p (V n) = k at hval
  rw [padicValRat.mul hr hn, padicValRat.of_int, hval, ← neg_le_iff_add_nonneg] at hle
  rw [mul_neg] at hlt
  exact hlt.not_ge hle

end Turns.Circuit
