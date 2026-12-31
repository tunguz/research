import Turns.ReversalRepeatFinLinkBase
import Turns.ReversalFinitePack

/-! # Computing one homogeneous slice of a repeated-coordinate substitution

We expand the power of the D variable first. The remaining univariate
polynomial in M has nonnegative integer coefficients before reduction
modulo three. Its value at one gives a strict bound for the radix.
-/

namespace Turns.Reversal.Poles.Secondary.Diag

def digit (a r j k : ℕ) : ℕ :=
  let s := a + 2*r + 2*j + 1
  let B := 2^s
  (((1+B)^a * (1+2*B)^r * (1+B+2*B^2)^j) >>> (s*k)) % B

def entry (a r h n d : ℕ) : ℕ :=
  if d ≤ n then (Nat.choose h d * 2^d * digit a r (h-d) (n-d)) % 3 else 0

def terms (a r h n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (h+1)).filterMap fun d =>
    let c := entry a r h n d
    if c = 0 then none else some (n-d,d,c)

open Polynomial

private theorem digit_of_eval (P : Polynomial ℕ) {B : ℕ} (h : P.eval 1 < B) (k : ℕ) :
    P.eval B / B^k % B = P.coeff k := by
  induction k generalizing P with
  | zero =>
    rw [pow_zero, Nat.div_one]
    exact (Pack.coeff_zero_eq_mod ((Pack.coeff_le_eval_one P 0).trans_lt h)).symm
  | succ k ih =>
    have hp : 0 < B := (Nat.zero_le _).trans_lt h
    have h₀ : P.coeff 0 < B := (Pack.coeff_le_eval_one P 0).trans_lt h
    have hd : P.divX.eval 1 < B := by
      rw [Pack.eval_step P 1, one_mul] at h
      omega
    rw [pow_succ',← Nat.div_div_eq_div_mul,Pack.eval_step P B,
      Nat.mul_add_div hp, Nat.div_eq_of_lt h₀, Nat.add_zero, ih _ hd, coeff_divX]

noncomputable def factor (a r j : ℕ) : Polynomial ℕ :=
  (1+X)^a * (1+2*X)^r * (1+X+2*X^2)^j

theorem digit_eq (a r j k : ℕ) : digit a r j k = (factor a r j).coeff k := by
  let s := a + 2*r + 2*j + 1
  have hb : (factor a r j).eval 1 < 2^s := by
    rw [show 2^s = 2^a * 4^r * 4^j * 2 by simp only [s,pow_add,pow_mul, pow_one]; rfl]
    norm_num [factor]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show 3 ≤ 4 by decide) r))).trans_lt (by have hh : 0 < (2:ℕ)^a * 4^r * 4^j := (by positivity); omega)
  rw [← digit_of_eval _ hb]
  simp only [digit,Nat.shiftRight_eq_div_pow,pow_mul, factor,eval_mul,eval_pow,eval_add,
    eval_one,eval_X,eval_ofNat,s]

end Turns.Reversal.Poles.Secondary.Diag
