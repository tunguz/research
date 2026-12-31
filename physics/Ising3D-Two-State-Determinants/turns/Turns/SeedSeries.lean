import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Int.Defs

/-! # Integer series for the binary interpolation witness

The coefficient equations for an exponential are checked over the integers,
so reduction modulo two is only needed for products of the resulting units.
-/

namespace Turns.Seed

open Finset

/-- Degree `n` of the product of two integer series. -/
def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), a k * b (n - k)

/-- Prescribe `t A' = D A` and `A(0) = 1` through degree `N`. -/
def ExpJet (d a : ℕ → ℤ) (N : ℕ) : Prop :=
  a 0 = 1 ∧ ∀ n ≤ N, (n : ℤ) * a n = conv d a n

/-- The triangular equations determine the coefficients without division. -/
theorem expJet_unique {d a b : ℕ → ℤ} {N : ℕ} (h₀ : d 0 = 0)
    (ha : ExpJet d a N) (hb : ExpJet d b N) : ∀ n ≤ N, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hz : n = 0
    · rw [hz, ha.1, hb.1]
    apply Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hz)
    rw [ha.2 n hn, hb.2 n hn]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · rw [hk, h₀, zero_mul, zero_mul]
    rw [ih (n - k) (by omega) (by omega)]

private theorem square_int_mod_two (x : ℤ) : x * x % 2 = x % 2 := by
  rw [Int.mul_emod]
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h <;> rw [h] <;> decide

/-- Paired summands vanish modulo two. Only the central summand in even
degree can survive. -/
theorem square_mod_two (a : ℕ → ℤ) (n : ℕ) :
    conv a a n % 2 = if n % 2 = 0 then a (n / 2) % 2 else 0 := by
  let f (k : ℕ) := a k * a (n - k)
  have split_sum (l r : ℕ) (h : n + 1 = l + r) :
      conv a a n = (∑ k ∈ range l, f k) + ∑ k ∈ range r, f k := by
    change (∑ k ∈ range (n + 1), f k) = _
    rw [h, sum_range_add, ← sum_range_reflect (fun k => f (l + k)) r]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    have he : l + (r - 1 - k) = n - k := by omega
    simp only [f, he, show n - (n - k) = k by omega, mul_comm]
  split
  · rw [split_sum (n / 2 + 1) (n / 2) (by omega), sum_range_succ]
    have hc : f (n / 2) % 2 = a (n / 2) % 2 := by
      unfold f
      rw [show n - n / 2 = n / 2 by omega, square_int_mod_two]
    omega
  · rw [split_sum (n / 2 + 1) (n / 2 + 1) (by omega)]
    omega

end Turns.Seed
