import Turns.Pressure22Digits

/-! # Omitting a single boundary bit -/

namespace Turns.Pressure.Ternary
open Packed

def parity (i : ℕ) : ℕ → Bool
  | 0 => false
  | m+1 => parity i m ^^ i.testBit m

theorem parity_flip (i j k : ℕ) :
    parity (i ^^^ 2^j) k = if j < k then !parity i k else parity i k := by
  induction k with
  | zero => simp [parity]
  | succ k ih =>
    rw [parity, parity, ih, Nat.testBit_xor, Nat.testBit_two_pow]
    rcases lt_trichotomy j k with hj | rfl | hj
    · simp [hj, hj.ne, hj.trans (Nat.lt_succ_self k)]
    · simp
    · simp [hj.ne', Nat.not_lt_of_ge hj, Nat.not_lt_of_ge hj.le]

@[simp] theorem parity_zero (n : ℕ) : parity 0 n = false := by
  induction n <;> simp_all [parity]

theorem parity_mod (i n : ℕ) {k : ℕ} (hk : k ≤ n) :
    parity (i % 2^n) k = parity i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parity, parity, ih (by omega), Nat.testBit_mod_two_pow]
    simp [show k < n by omega]

def Valid (n i : ℕ) : Prop := i < 2^(n+1) ∧ parity i (n+1) = false

theorem Valid.toggles {n i j k : ℕ} (hi : Valid n i) (hj : j < n+1) (hk : k < n+1) :
    Valid n (i ^^^ 2^j ^^^ 2^k) := by
  refine ⟨xor_lt (xor_lt hi.1 hj) hk, ?_⟩
  rw [parity_flip, parity_flip, ite_eq_left hk, ite_eq_left hj, hi.2]
  rfl

theorem Valid.highest {n i : ℕ} (hi : Valid n i) : parity (i % 2^n) n = i.testBit n := by
  rw [parity_mod _ _ le_rfl]
  have h := hi.2
  rw [parity] at h
  cases h1 : parity i n <;> cases h2 : i.testBit n <;> simp_all

theorem Valid.zero {n i : ℕ} (hi : Valid n i) (h : i % 2^n = 0) : i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  rcases lt_trichotomy j n with hj | rfl | hj
  · have ht := congrArg (fun x : ℕ => x.testBit j) h
    simpa [Nat.testBit_mod_two_pow, hj] using ht
  · rw [← hi.highest, h, parity_zero]
  · exact Nat.testBit_lt_two_pow (hi.1.trans_le (Nat.pow_le_pow_right (by decide) hj))

theorem pmask_bit (n i j t : ℕ) (hj : j ≤ n) (hi : i < 2^n) (ht : t < 69) :
    (pmask n j).testBit (70*i+t) = parity i j := by
  induction j with
  | zero => simp [pmask, parity]
  | succ j ih =>
    rw [pmask, parity, Nat.testBit_xor, ih (by omega), Nat.testBit_xor,
      testBit_mask 69 n j i t hj hi ht, testBit_copies 70 _ _ _ _ (by decide) hi (by omega),
      Nat.testBit_two_pow_sub_one]
    simp [ht]

theorem lane_pmask (n i x : ℕ) (hi : i < 2^n) :
    lane 69 i (x &&& pmask n n) = if parity i n then lane 69 i x else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 69
  · rw [testBit_lane _ _ _ _ ht, Nat.testBit_and, pmask_bit n i _ t le_rfl hi ht]
    split <;> simp_all [testBit_lane _ _ _ _ ht]
  · split <;> simp only [lane, Nat.testBit_mod_two_pow, decide_eq_false ht,
      Bool.false_and, Nat.zero_testBit]

theorem lane_toggle (n i x : ℕ) {k : ℕ} (hk : k < n+1) :
    lane 69 (i % 2^n) (toggle n k x) = lane 69 ((i ^^^ 2^k) % 2^n) x := by
  rw [toggle, Nat.xor_mod_two_pow]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with ht | rfl
  · rw [ite_eq_left ht, lane_flip _ _ _ _ _ ht (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) ht)]
  · simp

end Turns.Pressure.Ternary
