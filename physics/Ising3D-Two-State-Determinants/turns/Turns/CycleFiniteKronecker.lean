import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Carry-free evaluation of natural polynomials

A single integer evaluation determines a polynomial with natural
coefficients bounded strictly by the evaluation base. An upper bound
for every coefficient is the evaluation at one. Taking a power of two
as the base allows integer arithmetic to check convolution identities.
-/

namespace Turns.CycleFinite

open Finset Polynomial

private theorem digit_sum {B : ℕ} (n i : ℕ) (h : i < n)
    (f : ℕ → ℕ) (hf : ∀ j, f j < B) :
    ((∑ j ∈ range n, f j * B ^ j) / B ^ i) % B = f i := by
  induction n generalizing i f with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ, ← mul_assoc, ← sum_mul]
    rw [Nat.add_comm]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 0)]
    | succ i =>
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hB,
        Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact ih i (Nat.lt_of_succ_lt_succ h) (fun j => f (j+1)) (fun j => hf _)

/-- Coefficient extraction as an ordinary base-`B` digit. -/
theorem coeff_eq_digit {p : Polynomial ℕ} {B : ℕ} (hp : ∀ j, p.coeff j < B) (i : ℕ) :
    p.coeff i = (p.eval B / B ^ i) % B := by
  let n := max p.natDegree i + 1
  have hd : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hi : i < n := Nat.lt_succ_of_le (le_max_right _ _)
  rw [eval_eq_sum_range' hd]
  exact (digit_sum n i hi _ hp).symm

/-- Kronecker evaluation is injective within the indicated coefficient bounds. -/
theorem eq_of_eval_of_coeff_lt {p q : Polynomial ℕ} {B : ℕ}
    (hp : ∀ i, p.coeff i < B) (hq : ∀ i, q.coeff i < B)
    (he : p.eval B = q.eval B) : p = q := by
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro i
  rw [coeff_eq_digit hp i, coeff_eq_digit hq i, he]

theorem coeff_le_eval_one (p : Polynomial ℕ) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  let n := max p.natDegree i + 1
  have hd : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hi : i ∈ range n := mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  rw [eval_eq_sum_range' hd]
  simp only [one_pow, mul_one]
  exact single_le_sum (f := p.coeff) (fun _ _ => Nat.zero_le _) hi

/-- A certificate test requiring just two evaluations on each side. -/
theorem eq_of_eval_of_eval_one_lt {p q : Polynomial ℕ} {B : ℕ}
    (hp : p.eval 1 < B) (hq : q.eval 1 < B)
    (he : p.eval B = q.eval B) : p = q :=
  eq_of_eval_of_coeff_lt (fun i => lt_of_le_of_lt (coeff_le_eval_one p i) hp)
    (fun i => lt_of_le_of_lt (coeff_le_eval_one q i) hq) he

end Turns.CycleFinite
