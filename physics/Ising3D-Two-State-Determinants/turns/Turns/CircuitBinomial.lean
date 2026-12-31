import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Binomial valuations at a pole

For a rational exponent of negative valuation, every descending numerator
factor has the same valuation. Legendre's formula then identifies the scaled
valuation with the base-`p` digit sum divided by `p - 1`.
-/

namespace Turns.Circuit

open Finset

/-- Generalized binomial coefficient with rational upper index. -/
def binom (r : ℚ) (k : ℕ) : ℚ :=
  (∏ i ∈ range k, (r - i)) / k.factorial

/-- The product convention agrees with Mathlib's generalized binomial coefficient. -/
theorem binom_eq_choose (r : ℚ) (k : ℕ) : binom r k = Ring.choose r k := by
  have h : (descPochhammer ℤ k).smeval r = ∏ i ∈ range k, (r - i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
      simp [nsmul_eq_mul]
  rw [binom, Ring.choose_eq_smul, h, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Hence `binom` really is the coefficient of the formal series `(1 + X)^r`. -/
theorem coeff_binomialSeries_eq_binom (r : ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.binomialSeries ℚ r) = binom r k := by
  rw [PowerSeries.binomialSeries_coeff, binom_eq_choose, smul_eq_mul, mul_one]

variable {p : ℕ} [hp : Fact p.Prime] {r : ℚ} {m : ℕ}

private theorem descending_factor (hm : 0 < m) (hr : padicValRat p r = -(m : ℤ)) (i : ℕ) :
    r - i ≠ 0 ∧ padicValRat p (r - i) = -(m : ℤ) := by
  have hne : r ≠ (i : ℚ) := by
    intro h
    rw [h, padicValRat.of_nat] at hr
    omega
  refine ⟨sub_ne_zero.mpr hne, ?_⟩
  by_cases hi : i = 0
  · simpa [hi] using hr
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, padicValRat.zero] at hr
    omega
  rw [sub_eq_add_neg, padicValRat.add_eq_of_lt _ hr0
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hi)), hr]
  · rw [hr, padicValRat.neg, padicValRat.of_nat]
    omega
  · simpa [sub_eq_add_neg] using sub_ne_zero.mpr hne

/-- The descending product contributes `-km`, and the factorial contributes
`-vₚ(k!)`. The numerator has no zero factor. -/
theorem valuation_binom (hm : 0 < m) (hr : padicValRat p r = -(m : ℤ)) (k : ℕ) :
    binom r k ≠ 0 ∧
      padicValRat p (binom r k) = -(k : ℤ) * m - multiplicity p k.factorial := by
  have hprod (n : ℕ) : ∏ i ∈ range n, (r - i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => (descending_factor hm hr i).1
  have hval : padicValRat p (∏ i ∈ range k, (r - i)) = -(k : ℤ) * m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, padicValRat.mul (hprod k) (descending_factor hm hr k).1,
        (descending_factor hm hr k).2, ih, Nat.cast_succ]
      ring
  have hf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  refine ⟨div_ne_zero (hprod k) hf, ?_⟩
  rw [binom, padicValRat.div (hprod k) hf, hval, padicValRat.of_nat]

/-- Legendre's digit-sum formula after rescaling at the critical slope. -/
theorem binom_scaled (hm : 0 < m) (hr : padicValRat p r = -(m : ℤ)) (k : ℕ) :
    (padicValRat p (binom r k) : ℚ) + k * ((m : ℚ) + 1 / ((p : ℚ) - 1)) =
      ((p.digits k).sum : ℚ) / ((p : ℚ) - 1) := by
  have hsub := congrArg (fun n : ℕ => (n : ℚ))
    (hp.out.sub_one_mul_multiplicity_factorial (n := k))
  rw [Nat.cast_mul, Nat.cast_pred hp.out.pos, Nat.cast_sub (Nat.digit_sum_le p k)] at hsub
  have hp' : 0 < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
  rw [(valuation_binom hm hr k).2]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  field_simp
  linarith

/-- Every nonconstant binomial term has scaled valuation at least `1/(p-1)`. -/
theorem binom_bound (hm : 0 < m) (hr : padicValRat p r = -(m : ℤ)) {k : ℕ} (hk : 0 < k) :
    binom r k ≠ 0 ∧ 1 / ((p : ℚ) - 1) ≤
      (padicValRat p (binom r k) : ℚ) + k * ((m : ℚ) + 1 / ((p : ℚ) - 1)) := by
  refine ⟨(valuation_binom hm hr k).1, ?_⟩
  rw [binom_scaled hm hr]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (by exact_mod_cast hp.out.one_le))
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hk.ne'
  rw [hp.out.sub_one_mul_multiplicity_factorial] at h
  have hd : 1 ≤ (p.digits k).sum := by omega
  exact_mod_cast hd

/-- At every prime power, the scaled valuation attains the lower bound. -/
theorem binom_exact (hm : 0 < m) (hr : padicValRat p r = -(m : ℤ)) (j : ℕ) :
    (padicValRat p (binom r (p ^ j)) : ℚ) +
      ((p ^ j : ℕ) : ℚ) * ((m : ℚ) + 1 / ((p : ℚ) - 1)) = 1 / ((p : ℚ) - 1) := by
  have hd := Nat.digits_base_pow_mul (k := j) hp.out.one_lt Nat.one_pos
  rw [mul_one, Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt] at hd
  rw [binom_scaled hm hr, hd]
  simp [List.sum_replicate]

end Turns.Circuit
