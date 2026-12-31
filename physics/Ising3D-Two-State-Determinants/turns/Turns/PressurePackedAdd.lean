import Turns.PressurePackedLane

/-!
# Addition of packed transfer entries

After each mask and shift the guard bit immediately below a lane is zero.
Thus the sum of the two lower parts cannot carry into that lane.
-/

namespace Turns.Pressure.Packed

private theorem shift_add_no_carry (x y j : ℕ)
    (hx : j ≠ 0 → x.testBit (j - 1) = false)
    (hy : j ≠ 0 → y.testBit (j - 1) = false) :
    (x + y) >>> j = (x >>> j) + (y >>> j) := by
  cases j with
  | zero => simp
  | succ i =>
    have small (a : ℕ) (ha : a.testBit i = false) : a % 2 ^ (i + 1) < 2 ^ i := by
      apply Nat.lt_of_not_ge
      intro h
      have hc := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h
        (Nat.mod_lt a (Nat.two_pow_pos (i + 1)))
      simp [ha] at hc
    have h₁ := small x (hx (Nat.succ_ne_zero i))
    have h₂ := small y (hy (Nat.succ_ne_zero i))
    have hn : ¬2 ^ (i + 1) ≤ x % 2 ^ (i + 1) + y % 2 ^ (i + 1) := by
      rw [Nat.pow_succ] at h₁ h₂ ⊢
      omega
    simp only [Nat.shiftRight_eq_div_pow, Nat.add_div (Nat.two_pow_pos _),
      ite_eq_right hn, Nat.add_zero]

private theorem testBit_masked (w n b x i t : ℕ) (hi : i < 2 ^ n) (ht : t ≤ w) :
    (x &&& copies (w + 1) (2 ^ (w - b) - 1) n).testBit ((w + 1) * i + t) =
      (x.testBit ((w + 1) * i + t) && decide (t < w - b)) := by
  have hle : 2 ^ (w - b) ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos := Nat.two_pow_pos (w - b)
  rw [Nat.testBit_and, testBit_copies _ _ _ _ _ (by omega) hi (by omega),
    Nat.testBit_two_pow_sub_one]

private theorem guard_zero (w n b x i : ℕ) (hb : b ≤ w) (hi : i < 2 ^ n)
    (hnz : (w + 1) * i ≠ 0) :
    ((x &&& copies (w + 1) (2 ^ (w - b) - 1) n) <<< b).testBit
      ((w + 1) * i - 1) = false := by
  cases i with
  | zero => simp at hnz
  | succ i =>
    rw [Nat.testBit_shiftLeft, Nat.mul_succ,
      show (w + 1) * i + (w + 1) - 1 - b = (w + 1) * i + (w - b) by omega,
      testBit_masked w n b x i (w - b) (by omega) (by omega)]
    simp

private theorem lane_masked_shift (w n b x i : ℕ) (hb : b ≤ w) (hi : i < 2 ^ n) :
    lane w i ((x &&& copies (w + 1) (2 ^ (w - b) - 1) n) <<< b) =
      2 ^ b * lane w i x % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w
  · rw [testBit_lane _ _ _ _ ht, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_two_pow_mul]
    by_cases ht' : b ≤ t
    · rw [show (w + 1) * i + t - b = (w + 1) * i + (t - b) by omega,
        testBit_masked w n b x i (t - b) hi (by omega),
        testBit_lane w i x _ (by omega)]
      simp [ht, ht', show (w + 1) * i + t ≥ b by omega, show t - b < w - b by omega]
    · have hl : ¬t ≥ b := ht'
      cases i with
      | zero => simp [hl]
      | succ i =>
        rw [Nat.mul_succ, show (w + 1) * i + (w + 1) + t - b =
            (w + 1) * i + (w + 1 + t - b) by omega,
          testBit_masked w n b x i (w + 1 + t - b) (by omega) (by omega)]
        simp [hl, show ¬ w + 1 + t - b < w - b by omega]
  · simp [lane, ht]

/-- Each entry is updated independently, modulo its capacity. -/
theorem lane_addShift (w n b x y i : ℕ) (hb : b ≤ w) (hi : i < 2^n) :
    lane w i (addShift w n b x y) = (lane w i x + 2^b * lane w i y) % 2^w := by
  have hz := guard_zero w n 0 x i (by omega) hi
  have hm := lane_masked_shift w n 0 x i (by omega) hi
  simp only [Nat.sub_zero, Nat.shiftLeft_zero, Nat.pow_zero, Nat.one_mul] at hz hm
  rw [addShift, lane, shift_add_no_carry _ _ _ hz (guard_zero w n b y i hb hi),
    Nat.add_mod]
  rw [← lane, ← lane, hm, lane_masked_shift w n b y i hb hi, ← Nat.add_mod]

end Turns.Pressure.Packed
