import Turns.PressurePackedLane

/-!
# Permuting the entries of a packed transfer table

An index bit is constant on blocks of `2^k` consecutive entries.
The mask selects alternate blocks, and the two shifts exchange adjacent blocks.
-/

namespace Turns.Pressure.Packed

/-- All data bits in an entry see the same mask bit. -/
theorem testBit_mask (w n k i t : ℕ) (hk : k < n) (hi : i < 2^n) (ht : t < w) :
    (mask w n k).testBit ((w + 1) * i + t) = !i.testBit k := by
  let q := i / 2 ^ (k + 1)
  let r := i % 2 ^ (k + 1)
  have hq : q < 2 ^ (n - (k + 1)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
    exact hi
  have hr : r < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrt : (w + 1) * r + t < (w + 1) * 2 ^ (k + 1) := by
    have h := Nat.mul_le_mul_left (w + 1) hr
    rw [Nat.mul_succ] at h
    omega
  have ha : 2 ^ ((w + 1) * 2 ^ k) - 1 < 2 ^ ((w + 1) * 2 ^ (k + 1)) := by
    have h := Nat.pow_le_pow_right (by decide : 2 > 0)
      (Nat.mul_le_mul_left (w + 1) (Nat.pow_le_pow_right (by decide : 2 > 0)
        (Nat.le_succ k)))
    have hp := Nat.two_pow_pos ((w + 1) * 2 ^ k)
    exact lt_of_lt_of_le (Nat.sub_lt hp (by decide)) h
  have hpos : (w + 1) * i + t =
      (w + 1) * 2 ^ (k + 1) * q + ((w + 1) * r + t) := by
    rw [Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add, Nat.div_add_mod]
  have hb : r.testBit k = i.testBit k := by simp [r]
  rw [mask, Nat.one_shiftLeft, hpos, testBit_copies _ _ _ _ _ ha hq hrt, Nat.testBit_two_pow_sub_one, ← hb]
  by_cases h : r < 2 ^ k
  · have h' := Nat.mul_le_mul_left (w + 1) h
    rw [Nat.mul_succ] at h'
    simp [Nat.testBit_lt_two_pow h, show (w + 1) * r + t < (w + 1) * 2 ^ k by omega]
  · have h' := Nat.mul_le_mul_left (w + 1) (Nat.le_of_not_gt h)
    simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt h) hr,
      show ¬(w + 1) * r + t < (w + 1) * 2 ^ k by omega]

theorem lane_mask (w n k x i : ℕ) (hk : k < n) (hi : i < 2^n) :
    lane w i (x &&& mask w n k) = if i.testBit k then 0 else lane w i x := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w
  · rw [testBit_lane _ _ _ _ ht, Nat.testBit_and, testBit_mask _ _ _ _ _ hk hi ht]
    cases h : i.testBit k <;> simp [testBit_lane _ _ _ _ ht]
  · split <;> simp [lane, ht]


theorem xor_of_false (i k : ℕ) (hi : i.testBit k = false) :
    i ^^^ 2^k = i + 2^k := by
  have he : Even (i / 2 ^ k) := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hi
    rw [Nat.even_iff]
    simp only [decide_eq_false_iff_not] at hi
    omega
  have h := Nat.mod_add_div (i ^^^ 2 ^ k) (2 ^ k)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_self, Nat.xor_zero,
    Nat.div_self (Nat.two_pow_pos k), Nat.xor_one_of_even he, Nat.mul_add,
    Nat.mul_one, ← Nat.add_assoc, Nat.mod_add_div] at h
  exact h.symm

theorem xor_of_true (i k : ℕ) (hi : i.testBit k = true) :
    i ^^^ 2^k = i - 2^k := by
  have h := xor_of_false (i ^^^ 2^k) k (by simp [hi])
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
  omega

/-- Flipping an index bit is exactly the exchange of adjacent blocks. -/
theorem lane_flip (w n k x i : ℕ) (hk : k < n) (hi : i < 2^n) :
    lane w i (flip w n k x) = lane w (i ^^^ 2^k) x := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w
  · rw [testBit_lane _ _ _ _ ht, testBit_lane _ _ _ _ ht]
    simp only [flip, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
      Nat.testBit_shiftRight, testBit_mask _ _ _ _ _ hk hi ht]
    have hs : (w + 1) * 2 ^ k + ((w + 1) * i + t) = (w + 1) * (i + 2 ^ k) + t := by
      rw [Nat.mul_add]
      omega
    by_cases h : 2 ^ k ≤ i
    · have hh := Nat.mul_le_mul_left (w + 1) h
      have hle : (w + 1) * i + t ≥ (w + 1) * 2 ^ k := by omega
      have hsub : (w + 1) * i + t - (w + 1) * 2 ^ k = (w + 1) * (i - 2 ^ k) + t := by
        rw [Nat.mul_sub]
        omega
      have hb := Nat.testBit_two_pow_add_eq (i - 2^k) k
      rw [Nat.add_sub_of_le h] at hb
      rw [hsub, testBit_mask _ _ _ _ _ hk (Nat.lt_of_le_of_lt (Nat.sub_le i (2^k)) hi) ht, ← hb, hs]
      cases he : i.testBit k
      · simp [hle, xor_of_false _ _ he]
      · simp [hle, xor_of_true _ _ he]
    · have he := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge h)
      have hm := Nat.mul_le_mul_left (w + 1) (Nat.lt_of_not_ge h)
      rw [Nat.mul_succ] at hm
      have hlt : ¬ ((w + 1) * i + t ≥ (w + 1) * 2 ^ k) := by omega
      simp [he, hlt, hs, xor_of_false _ _ he]
  · simp [lane, ht]

end Turns.Pressure.Packed
