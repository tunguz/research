import Mathlib.Tactic.Ring

/-! # Packing scalar walk multiplicities

Each occurrence contributes a one to its own base-`2^148` digit. The
total length bound prevents carries, even when distinct walks land
on the same digit.
-/

namespace Turns.Seed

def digit (w n : ℕ) := (w >>> (148 * n)) % 2^148

def encode (l : List ℕ) := (l.map (fun n => (1 : ℕ) <<< (148 * n))).sum

@[simp] theorem encode_append (l m : List ℕ) : encode (l ++ m) = encode l + encode m := by
  simp [encode]

theorem encode_shift (l : List ℕ) (a : ℕ) :
    encode (l.map (fun n => n + a)) = (encode l <<< (148 * a)) := by
  induction l with
  | nil => simp [encode, Nat.shiftLeft_eq]
  | cons b l ih =>
    rw [Nat.shiftLeft_eq] at ih
    rw [List.map_cons, Nat.shiftLeft_eq]
    change (1 : ℕ) <<< (148 * (b + a)) + encode _ =
      ((1 : ℕ) <<< (148 * b) + encode l) * _
    rw [ih, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add]
    ring

private theorem splitDigits (b n : ℕ) (hb : 0 < b) (l : List ℕ) :
    ∃ r q : ℕ, r * b ≤ l.length * b^n ∧
      (l.map (fun i => b^i)).sum = r + b^n * (l.count n + b * q) := by
  induction l with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨r, q, hr, h⟩ := ih
    rw [List.map_cons, List.sum_cons, h, List.length_cons, Nat.add_mul, Nat.one_mul]
    rcases Nat.lt_trichotomy i n with hi | hi | hi
    · refine ⟨r + b^i, q, ?_, ?_⟩
      · rw [Nat.add_mul, ← Nat.pow_succ]
        exact Nat.add_le_add hr (Nat.pow_le_pow_right hb hi)
      · rw [List.count_cons_of_ne hi.ne]
        ring
    · subst i
      refine ⟨r, q, Nat.le_trans hr (Nat.le_add_right _ _), ?_⟩
      rw [List.count_cons_self]
      ring
    · refine ⟨r, q + b^(i - (n + 1)), Nat.le_trans hr (Nat.le_add_right _ _), ?_⟩
      rw [List.count_cons_of_ne hi.ne']
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
      rw [hk, Nat.add_sub_cancel_left, Nat.pow_add, Nat.pow_succ]
      ring

theorem digit_encode (l : List ℕ) (n : ℕ) (h : l.length < 2^148) :
    digit (encode l) n = l.count n := by
  let b : ℕ := 2^148
  have hb : 0 < b := by decide
  obtain ⟨r, q, hr, he⟩ := splitDigits b n hb l
  have hp : 0 < b ^ n := Nat.pow_pos hb
  have hl : r < b^n := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [Nat.mul_comm (b^n) b]
    exact Nat.lt_of_le_of_lt hr (Nat.mul_lt_mul_of_pos_right h hp)
  have hc : l.count n < b := Nat.lt_of_le_of_lt List.count_le_length h
  simp only [digit, encode, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.pow_mul]
  change ((l.map (fun i => b^i)).sum / b^n) % b = _
  rw [he, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

end Turns.Seed
