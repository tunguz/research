import Turns.Pressure22Model
import Turns.PressurePackedOps
import Mathlib.Data.ZMod.Basic

/-! # Exact ternary arithmetic in parallel lanes -/

namespace Turns.Pressure.Ternary
open Packed

def digit (x k : ℕ) : ℕ := x / 2^(3*k) % 8
def Good (x : ℕ) : Prop := ∀ k < 23, digit x k ≤ 3
def val (x k : ℕ) : ZMod 3 := digit x k

theorem digit_mod (x : ℕ) {k : ℕ} (hk : k < 23) :
    digit (x % 2^69) k = digit x k := by
  have hd : 2 ^ (3*k) * 8 ∣ (2 : ℕ)^69 := by
    rw [show 8 = (2 : ℕ)^3 by rfl, ← pow_add]
    exact pow_dvd_pow _ (by omega)
  rw [digit, digit, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self]

theorem digit_zero (x : ℕ) : digit (2^3*x) 0 = 0 := by
  simp [digit, show 8 = (2 : ℕ)^3 by rfl]

theorem digit_succ (x k : ℕ) : digit (2^3*x) (k+1) = digit x k := by
  rw [digit, digit, Nat.mul_succ, add_comm (3*k), pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ)^3)]

theorem digit_sum (x y : ℕ) (h : ∀ k < 23, digit x k + digit y k ≤ 7)
    {k : ℕ} (hk : k < 23) : digit (x+y) k = digit x k + digit y k := by
  have aux (j : ℕ) (hj : j ≤ k) :
      (x+y) / 2^(3*j) = x / 2^(3*j) + y / 2^(3*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hn : ¬ 8 ≤ x / 2^(3*j) % 8 + y / 2^(3*j) % 8 :=
        Nat.not_le_of_lt (Nat.lt_succ_of_le (h j (by omega)))
      rw [Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul, ih (by omega),
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_div (by decide : 0 < (2 : ℕ)^3), show 2^3 = (8 : ℕ) by rfl, ite_eq_right hn,
        add_zero]
  rw [digit, aux _ le_rfl, Nat.add_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h k hk))

theorem digit_and (x y k : ℕ) : digit (x &&& y) k = digit x k &&& digit y k := by
  simp only [digit, show 8 = (2 : ℕ)^3 by rfl, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem lane_and (x y i : ℕ) : lane 69 i (x &&& y) = lane 69 i x &&& lane 69 i y := by
  simp only [lane, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem lane_copies (a i n : ℕ) (ha : a < 2^69) (hi : i < 2^n) :
    lane 69 i (copies 70 a n) = a := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 69
  · rw [testBit_lane _ _ _ _ ht]
    exact testBit_copies 70 a n i t (by omega) hi (by omega)
  · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp only [lane, Nat.testBit_mod_two_pow, decide_eq_false ht, Bool.false_and]

private theorem low_mask {k : ℕ} (hk : k < 23) : digit low k = 3 ∧ digit oneMask k = 1 :=
  (by decide +kernel : ∀ m : Fin 23, digit low m = 3 ∧ digit oneMask m = 1) ⟨k,hk⟩

theorem digit_low (x n i k : ℕ) (hi : i < 2^n) (hk : k < 23) :
    digit (lane 69 i (x &&& copies 70 low n)) k = digit (lane 69 i x) k % 4 := by
  rw [lane_and, lane_copies _ _ _ (by decide) hi, digit_and, (low_mask hk).1]
  exact Nat.and_two_pow_sub_one_eq_mod _ 2

theorem digit_carry (x n i k : ℕ) (hi : i < 2^n) (hk : k < 23) :
    digit (lane 69 i ((x >>> 2) &&& copies 70 oneMask n)) k =
      digit (lane 69 i x) k / 4 := by
  rw [lane_and, lane_copies _ _ _ (by decide) hi, digit_and, (low_mask hk).2,
    show 1 = (2:ℕ)^1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [lane, lane, digit_mod _ hk, digit_mod _ hk]
  simp only [digit, Nat.shiftRight_eq_div_pow]
  rw [show 8 = (4:ℕ) * 2 by rfl, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^1 ∣ 4 * 2)]
  simp only [Nat.div_div_eq_div_mul]
  rw [show (4 : ℕ) = 2^2 by rfl, mul_assoc, mul_comm (2^2), mul_assoc]
  rfl

theorem digit_reduce (x n i : ℕ) (hi : i < 2^n) {k : ℕ} (hk : k < 23) :
    digit (lane 69 i (reduce n x)) k =
      digit (lane 69 i x) k % 4 + digit (lane 69 i x) k / 4 := by
  rw [reduce, lane_addShift _ _ _ _ _ _ (by decide) hi, pow_zero, one_mul, digit_mod _ hk,
    digit_sum _ _ _ hk, digit_low _ _ _ _ hi hk, digit_carry _ _ _ _ hi hk]
  intro j hj
  rw [digit_low _ _ _ _ hi hj, digit_carry _ _ _ _ hi hj]
  unfold digit
  omega

theorem reduce_spec (x n i : ℕ) (hi : i < 2^n)
    (h : ∀ k < 23, digit (lane 69 i x) k ≤ 6) :
    Good (lane 69 i (reduce n x)) ∧
      ∀ k < 23, val (lane 69 i (reduce n x)) k = val (lane 69 i x) k := by
  constructor
  · intro k hk
    rw [digit_reduce _ _ _ hi hk]
    have := h k hk
    omega
  · intro k hk
    rw [val, digit_reduce _ _ _ hi hk, val]
    have := h k hk
    generalize digit (lane 69 i x) k = t at *
    interval_cases t <;> decide

end Turns.Pressure.Ternary
