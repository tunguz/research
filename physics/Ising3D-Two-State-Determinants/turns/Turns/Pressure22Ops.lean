import Turns.Pressure22Parity
import Ising.Shared.Strips.Slices.StripEval

/-! # Elementary ternary operations and their polynomial interpretation -/

namespace Turns.Pressure.Ternary
open Packed Finset Polynomial
abbrev Poly := Polynomial (ZMod 3)

/-- Valid digits and agreement on all degrees through 22. -/
def Fits (x : ℕ) (P : Poly) : Prop := Good x ∧ ∀ k < 23, val x k = P.coeff k

variable {x y n i : ℕ} {P Q : Poly}

theorem Fits.zero : Fits 0 0 := by
  constructor <;> intro k _ <;> simp [digit, val]

theorem Fits.one : Fits 1 1 := by
  have d (k : ℕ) : digit 1 k = if k = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · subst k
      rfl
    · have h : 1 < 2^(3*k) := Nat.one_lt_two_pow (by omega)
      rw [digit, Nat.div_eq_of_lt h, ite_eq_right hk]
  constructor
  · intro k _
    rw [d]
    split <;> decide
  · intro k _
    rw [val, d, coeff_one]
    split <;> simp

theorem Fits.mod (h : Fits x P) : Fits (x % 2^69) P := by
  constructor
  · intro k hk
    rw [digit_mod x hk]
    exact h.1 k hk
  · intro k hk
    rw [val, digit_mod x hk]
    exact h.2 k hk

theorem Fits.shift (h : Fits x P) : Fits (2^3*x) (X * P) := by
  constructor
  · intro k hk
    cases k with
    | zero => rw [digit_zero]; decide
    | succ j => rw [digit_succ]; exact h.1 j (by omega)
  · intro k hk
    cases k with
    | zero => rw [val, digit_zero, Nat.cast_zero, coeff_X_mul_zero]
    | succ j => rw [val, digit_succ, coeff_X_mul]; exact h.2 j (by omega)

theorem Fits.pow (h : Fits x P) (m : ℕ) : Fits ((2^3)^m*x) (X^m * P) := by
  induction m with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ' _ j, pow_succ' _ j, mul_assoc, mul_assoc]
    exact ih.shift

theorem Fits.sum_bounded (hx : Fits x P) (hy : Fits y Q) {k : ℕ} (hk : k < 23) :
    digit (x+y) k ≤ 6 ∧ val (x+y) k = (P+Q).coeff k := by
  have h : ∀ j < 23, digit x j + digit y j ≤ 6 :=
    fun j hj ↦ Nat.add_le_add (hx.1 j hj) (hy.1 j hj)
  rw [val, digit_sum x y (fun j hj ↦ Nat.le_succ_of_le (h j hj)) hk,
    Nat.cast_add, coeff_add]
  exact ⟨h k hk, congrArg₂ (· + ·) (hx.2 k hk) (hy.2 k hk)⟩

theorem Fits.addX (hi : i < 2^n) (hx : Fits (lane 69 i x) P)
    (hy : Fits (lane 69 i y) Q) : Fits (lane 69 i (reduce n (addShift 69 n 3 x y))) (P + X * Q) := by
  let z := addShift 69 n 3 x y
  have h (k : ℕ) (hk : k < 23) : digit (lane 69 i z) k ≤ 6 ∧
      val (lane 69 i z) k = (P + X * Q).coeff k := by
    rw [val, lane_addShift _ _ _ _ _ _ (by decide) hi, digit_mod _ hk]
    exact hx.sum_bounded hy.shift hk
  have he := reduce_spec z n i hi fun k hk ↦ (h k hk).1
  exact ⟨he.1, fun k hk ↦ (he.2 k hk).trans (h k hk).2⟩

/-- The contribution of a bond switches both endpoint bits. The omitted
bit needs no operation, because it is determined by the remaining bits. -/
theorem Fits.edge {j k : ℕ} (hj : j < n+1) (hk : k < n+1)
    (hx : Fits (lane 69 (i%2^n) x) P)
    (hy : Fits (lane 69 ((i ^^^ 2^j ^^^ 2^k)%2^n) x) Q) :
    Fits (lane 69 (i%2^n) (edge n j k x)) (P + X * Q) := by
  apply Fits.addX (Nat.mod_lt _ (Nat.two_pow_pos _)) hx
  rw [lane_toggle _ _ _ hj, lane_toggle _ _ _ hk]
  exact hy

private theorem lane_xor (x y i : ℕ) :
    lane 69 i (x ^^^ y) = lane 69 i x ^^^ lane 69 i y := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

private def pop (i j : ℕ) : ℕ := ((range j).filter fun k ↦ i.testBit k).card

private theorem lane_lower (x i n j : ℕ) (hj : j ≤ n) :
    lane 69 (i % 2^n) (Packed.vertical 69 n 3 x j) =
      ((2^3)^pop i j * lane 69 (i % 2^n) x) % 2^69 := by
  induction j with
  | zero =>
    rw [Packed.vertical, show pop i 0 = 0 by simp [pop], pow_zero, one_mul]
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 69))).symm
  | succ j ih =>
    rw [Packed.vertical, lane_weigh _ _ _ _ _ _ (by decide) hj
      (Nat.mod_lt i (Nat.two_pow_pos _)), ih (by omega), Nat.mul_mod_mod,
      Nat.testBit_mod_two_pow, decide_eq_true (show j < n from hj), Bool.true_and,
      pop, pop, range_add_one, filter_insert]
    split
    · rw [card_insert_of_notMem (by simp), pow_succ' _ (card _), mul_assoc]
    · rw [one_mul]

private theorem lane_vertical (x i n : ℕ) (hi : Valid n i) :
    lane 69 (i % 2^n) (vertical n x) =
      ((2^3)^pop i (n+1) * lane 69 (i % 2^n) x) % 2^69 := by
  have hm := Nat.mod_lt i (Nat.two_pow_pos n)
  unfold vertical
  dsimp only
  rw [lane_addShift 69 n 3 _ _ _ (by decide) hm, lane_xor, lane_pmask _ _ _ hm, hi.highest]
  rw [lane_lower x i n n le_rfl, pop, pop, range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp), pow_succ' _ (card _), mul_assoc,
      Nat.xor_self, zero_add, Nat.mul_mod_mod]
  · rw [Nat.xor_zero, mul_zero, add_zero, Nat.mod_mod]

theorem Fits.vertical (hi : Valid n i) (h : Fits (lane 69 (i % 2^n) x) P) :
    Fits (lane 69 (i % 2^n) (vertical n x))
      (X^((range (n+1)).filter fun k ↦ i.testBit k).card * P) := by
  rw [lane_vertical _ _ _ hi]
  exact (h.pow _).mod

end Turns.Pressure.Ternary
