import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Bitwise

/-!
# Carry-free checks of exact polynomial identities

The evaluation of a polynomial at 1 bounds each coefficient, including
the case of zero. When two polynomials have all coefficients below a
common integer base, equality of their packed evaluations in that base
implies equality in the polynomial semiring. No degree bound is needed.
-/
namespace Turns.Reversal.Pack
open Polynomial

theorem eval_step (P : Polynomial ℕ) (B : ℕ) :
    P.eval B = B * P.divX.eval B + P.coeff 0 := by
  simpa only [eval_add, eval_mul, eval_C, eval_X] using
    (congrArg (Polynomial.eval B) (X_mul_divX_add P)).symm

theorem coeff_le_eval_one (P : Polynomial ℕ) (n : ℕ) : P.coeff n ≤ P.eval 1 := by
  induction n generalizing P with
  | zero =>
    rw [eval_step]
    exact Nat.le_add_left _ _
  | succ n ih =>
    rw [eval_step, one_mul, ← coeff_divX]
    exact (ih P.divX).trans (Nat.le_add_right _ _)

theorem coeff_zero_eq_mod {B : ℕ} {P : Polynomial ℕ} (h : P.coeff 0 < B) :
    P.coeff 0 = P.eval B % B := by
  rw [eval_step, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem eq_of_eval_eq {B : ℕ} {P Q : Polynomial ℕ} (hB : 1 < B)
    (hP : ∀ n, P.coeff n < B) (hQ : ∀ n, Q.coeff n < B)
    (he : P.eval B = Q.eval B) : P = Q := by
  ext n
  induction n generalizing P Q with
  | zero => rw [coeff_zero_eq_mod (hP 0), coeff_zero_eq_mod (hQ 0), he]
  | succ n ih =>
    have h0 : P.coeff 0 = Q.coeff 0 := by
      rw [coeff_zero_eq_mod (hP 0), coeff_zero_eq_mod (hQ 0), he]
    rw [eval_step P, eval_step Q, h0] at he
    rw [← coeff_divX, ← coeff_divX]
    exact ih (fun i => by simpa only [coeff_divX] using hP (i+1))
      (fun i => by simpa only [coeff_divX] using hQ (i+1))
      (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hB) (Nat.add_right_cancel he))

theorem eq_of_eval_one_lt {B : ℕ} {P Q : Polynomial ℕ} (hB : 1 < B)
    (hP : P.eval 1 < B) (hQ : Q.eval 1 < B) (he : P.eval B = Q.eval B) : P = Q :=
  eq_of_eval_eq hB (fun n => lt_of_le_of_lt (coeff_le_eval_one P n) hP)
    (fun n => lt_of_le_of_lt (coeff_le_eval_one Q n) hQ) he


private noncomputable def unpackAux (k n : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range k, C ((n >>> (32*i)) % 4294967296) * X^i

/-- Each lane encodes a coefficient, with 18513 = 33 × 33 × 17 lanes. -/
noncomputable def unpack (n : ℕ) : Polynomial ℕ := unpackAux 18513 n

private theorem coeff_digits (n i k : ℕ) :
    (unpackAux k n).coeff i = if i < k then (n >>> (32*i)) % 4294967296 else 0 := by
  simp only [unpackAux, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem unpack_coeff (n i : ℕ) :
    (unpack n).coeff i = if i < 18513 then (n >>> (32*i)) % 4294967296 else 0 := by
  rw [unpack, coeff_digits]

private theorem eval_digits (n b k : ℕ) :
    (∑ i ∈ Finset.range k, (n / b^i % b) * b^i) = n % b^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, mul_comm (_ % b), Nat.mod_pow_succ]

theorem unpack_eval {n : ℕ} (h : n < 1 <<< (32*18513)) : (unpack n).eval 4294967296 = n := by
  have basepow (k : ℕ) : 1 <<< (32 * k) = ((2 : ℕ)^32)^k := by
    rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [basepow] at h
  rw [show 4294967296 = (2:ℕ)^32 from rfl]
  simp only [unpack, unpackAux, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Nat.shiftRight_eq_div_pow,
    pow_mul, show (4294967296 : ℕ) = 2^32 from rfl]
  exact (eval_digits n (2^32) 18513).trans (Nat.mod_eq_of_lt h)

theorem unpack_bound {n mask t : ℕ} (_ht : t < 32) (h : n &&& mask = n)
    (hm : ∀ i < 18513, (mask >>> (32*i)) % 4294967296 < 2^t) (i : ℕ) :
    (unpack n).coeff i < 2^t := by
  rw [unpack_coeff]
  split
  · next hi =>
      rw [← h, Nat.shiftRight_and_distrib, show 4294967296 = (2:ℕ)^32 from rfl,
        Nat.and_mod_two_pow]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (hm i hi)
  · exact Nat.two_pow_pos t

theorem eval_one_mod (P : Polynomial ℕ) :
    P.eval 1 % 4294967295 = P.eval 4294967296 % 4294967295 := by
  simp only [eval_eq_sum, Polynomial.sum]
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod P.support 4294967295
    (fun i => P.coeff i * 4294967296 ^ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_mod, Nat.mul_mod (P.coeff i) (4294967296 ^ i), Nat.pow_mod 4294967296]

theorem unpack_eval_one {n : ℕ} (h : n < 1 <<< (32*18513))
    (hc : ∀ i, (unpack n).coeff i ≤ 3) : (unpack n).eval 1 = n % 4294967295 := by
  have hb : (unpack n).eval 1 < 4294967295 := by
    simp only [unpack, unpackAux, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    apply Nat.lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ 3 ?_)
    · rw [Finset.card_range, smul_eq_mul]
      decide
    · intro i hi
      simpa only [unpack_coeff, ite_eq_left (Finset.mem_range.mp hi)] using hc i
  have he := eval_one_mod (unpack n)
  rwa [unpack_eval h, Nat.mod_eq_of_lt hb] at he

end Turns.Reversal.Pack
