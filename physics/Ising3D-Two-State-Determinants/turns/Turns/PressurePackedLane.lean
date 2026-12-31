import Turns.PressurePacked

/-!
# Bit positions in packed tables

The guard bits are excluded from all lane comparisons. Replication constructs
a mask by repeated doubling, so its position lemma also applies to large masks.
-/

namespace Turns.Pressure.Packed

theorem testBit_lane (w i x t : ℕ) (ht : t < w) :
    (lane w i x).testBit t = x.testBit ((w+1)*i+t) := by
  simp [lane, ht]

theorem lane_ext {w i x y : ℕ}
    (h : ∀ t < w, x.testBit ((w+1)*i+t) = y.testBit ((w+1)*i+t)) :
    lane w i x = lane w i y := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w
  · rw [testBit_lane _ _ _ _ ht, testBit_lane _ _ _ _ ht, h t ht]
  · simp [lane, ht]

/-- No copy contributes bits outside the stated width. -/
theorem testBit_copies_high (p a n j : ℕ) (ha : a < 2^p) (hj : p * 2^n ≤ j) :
    (copies p a n).testBit j = false := by
  induction n generalizing j with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hj))
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hj
    simp only [copies, Nat.testBit_or, Nat.testBit_shiftLeft, ih j (by omega),
      ih (j - p * 2^n) (by omega), Bool.and_false, Bool.or_false]

theorem testBit_copies (p a n i t : ℕ) (ha : a < 2^p) (hi : i < 2^n) (ht : t < p) :
    (copies p a n).testBit (p*i+t) = a.testBit t := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by simpa using hi
    simp [copies, hi0]
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    simp only [copies, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : i < 2^n
    · have hm := Nat.mul_le_mul_left p h
      rw [Nat.mul_succ] at hm
      have hlt : ¬(p * i + t ≥ p * 2^n) := by omega
      simp [hlt, ih i h]
    · have hm := Nat.mul_le_mul_left p (Nat.le_of_not_gt h)
      have hle : p * i + t ≥ p * 2^n := by omega
      have hsub : p * i + t - p * 2^n = p * (i - 2^n) + t := by
        rw [Nat.mul_sub]
        omega
      rw [testBit_copies_high _ _ _ _ ha hle, hsub, ih _ (by omega)]
      simp [hle]

end Turns.Pressure.Packed
