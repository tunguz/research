import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Kernel arithmetic for polynomials with signed integer coefficients.
The radix is a power of two. A bound on all coefficients is checked by
one mask, after translating the signed digits by the same offset. -/
open Polynomial Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PC3461.Evans.Pack

def digit (b z i : ℕ) := z / b^i % b

def word (b n : ℕ) (a : ℕ → ℕ) := ∑ i ∈ range n, a i * b^i

def ones (b n : ℕ) := (b^n - 1) / (b - 1)

theorem ones_spec {b : ℕ} (hb : 1 < b) (n : ℕ) :
    ones b n = ∑ i ∈ range n, b^i := by
  have h : (b-1) * (∑ i ∈ range n, b^i) + 1 = b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, add_right_comm, ih, pow_succ, mul_comm (b^n)]
      conv_rhs => lhs; rw [show b = (b-1)+1 by omega]
      rw [add_mul, one_mul, add_comm]
  unfold ones
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < b-1)]

theorem word_uniform {b : ℕ} (hb : 1 < b) (n v : ℕ) :
    word b n (fun _ => v) = v * ones b n := by
  rw [ones_spec hb, word, mul_sum]

theorem word_dec (b z n : ℕ) :
    word b n (digit b z) + b^n*(z/b^n) = z := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    unfold word at *
    rw [sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul, digit,
      mul_comm (z / b^n % b), mul_assoc, add_assoc, ← mul_add, Nat.mod_add_div, ih]

theorem word_eq {b z n : ℕ} (h : z < b^n) : word b n (digit b z) = z := by
  simpa [Nat.div_eq_of_lt h] using word_dec b z n

theorem word_read {b n : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n, a i < b) :
    ∀ i < n, digit b (word b n a) i = a i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have e : word b (n+1) a = a 0 + b * word b n (fun i => a (i+1)) := by
      rw [word, sum_range_succ', pow_zero, mul_one, add_comm, word, mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ']
      ring
    intro i hi
    have hp : 0 < b := Nat.zero_lt_of_lt (ha 0 (by omega))
    rw [e]
    cases i with
    | zero => simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0 (by omega))]
    | succ i =>
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt (ha 0 (by omega)), zero_add]
      exact ih (a := fun i => a (i+1)) (fun i hi => ha _ (by omega)) i (by omega)

theorem word_lt {b n : ℕ} {a : ℕ → ℕ}
    (ha : ∀ i < n, a i < b) : word b n a < b^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have h := ih fun i hi => ha i (by omega)
    have h' := Nat.mul_le_mul_right (b^n) (ha n (by omega))
    rw [Nat.succ_mul, mul_comm b (b^n)] at h'
    rw [word, sum_range_succ, pow_succ]
    unfold word at h
    omega

theorem digit_and (w x y i : ℕ) :
    digit (2^w) (x &&& y) i = digit (2^w) x i &&& digit (2^w) y i := by
  simp only [digit, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow]

def fits (b n r : ℕ) (z : ℤ) : Bool :=
  let v := z + ↑(r * ones b n)
  decide (0 ≤ v) && decide (v.toNat < b^n) &&
    decide ((v.toNat &&& ((2*r - 1) * ones b n)) = v.toNat)

theorem fits_read {w n r : ℕ} {z : ℤ} (hb : 1 < 2^w) (hr : 2*r ≤ 2^w) (hp : 0 < r)
    (hf : fits (2^w) n r z) (i : ℕ) (hi : i < n) :
    digit (2^w) (z + ↑(r * ones (2^w) n)).toNat i < 2*r := by
  let v := (z + ↑(r * ones (2^w) n)).toNat
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  have he := congrArg (fun a => digit (2^w) a i) hf.2
  rw [digit_and, ← word_uniform hb n (2*r-1),
    word_read (b := 2^w) (a := fun _ => 2*r-1) (by intros; omega) i hi] at he
  have h : digit (2^w) v i ≤ 2*r-1 := he.ge.trans Nat.and_le_right
  change digit (2^w) v i < 2*r
  omega

#print axioms word_dec
#print axioms fits_read
end PC3461.Evans.Pack
