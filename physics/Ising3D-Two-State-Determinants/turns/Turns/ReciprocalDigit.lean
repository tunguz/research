import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Signed coefficient extraction for the reciprocal walk recurrence

A digit counts signed terms. Their total number at length at most twelve
is bounded by `9^12`, well below half the radix. Rounded division drops
the low digit even when that digit or the entire packed integer is negative.
-/

namespace Turns.Reciprocal

def radix : ℤ := 2^42

private def strip (p : ℤ) : ℕ → ℤ
  | 0 => p
  | k+1 => (strip p k + 2^41) / radix

/-- The balanced base-`2^42` digit at position `k`, counting from zero. -/
def digit (p : ℤ) (k : ℕ) : ℤ := (strip p k + 2^41) % radix - 2^41

private theorem strip_succ (p : ℤ) (k : ℕ) :
    strip p (k+1) = strip ((p + 2^41) / radix) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [strip, ih, strip]

theorem digit_sum (f : ℕ → ℤ) (m k : ℕ) (hb : ∀ i, |f i| ≤ (9 : ℤ)^12)
    (hs : ∀ i, m < i → f i = 0) :
    digit (∑ i ∈ Finset.range (m+1), f i * radix^i) k = f k := by
  have step (g : ℕ → ℤ) (h : ∀ i, m < i → g i = 0) :
      (∑ i ∈ Finset.range (m+1), g i * radix^i) + 2^41 =
        g 0 + 2^41 + (∑ i ∈ Finset.range (m+1), g (i+1) * radix^i) * radix := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, h (m+1) (by omega)]
    simp only [zero_mul, add_zero, pow_zero, mul_one, pow_succ, Finset.sum_mul, mul_assoc]
    rw [add_assoc, add_comm]
  have bound (z : ℤ) (h : |z| ≤ (9 : ℤ)^12) :
      0 ≤ z + 2^41 ∧ z + 2^41 < radix := by
    have := abs_le.mp h
    have h₁ : (9 : ℤ)^12 ≤ 2^41 := by decide
    have h₂ : (9 : ℤ)^12 + 2^41 < radix := by decide
    omega
  induction k generalizing f with
  | zero =>
    obtain ⟨hl, hu⟩ := bound _ (hb 0)
    rw [digit, strip, step f hs, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hl hu,
      add_sub_cancel_right]
  | succ k ih =>
    obtain ⟨hl, hu⟩ := bound _ (hb 0)
    rw [digit, strip_succ, step f hs, Int.add_mul_ediv_right _ _ (by decide),
      Int.ediv_eq_zero_of_lt hl hu, zero_add]
    exact ih (fun i => f (i+1)) (fun i => hb (i+1)) (fun i hi => hs (i+1) (by omega))

end Turns.Reciprocal
