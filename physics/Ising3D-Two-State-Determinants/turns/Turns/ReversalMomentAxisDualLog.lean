import Turns.ReversalMomentAxisSingle
import Turns.AxisLog
import Mathlib.Algebra.DualNumber

/-!
# The logarithm through the first two weights on one active axis

Over the dual numbers the cubic term can appear at most once. Consequently
each coefficient is supplied by a single power in the logarithm. We cancel
the corresponding rational factor before any reduction of the coefficients.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries Finset TrivSqZeroExt

variable {A : Type*} [CommRing A] [Algebra ℚ A]

def dualLog (a b c : A) : (DualNumber A)⟦X⟧ :=
  logOf (1 - (C ((inl a : DualNumber A) + inr b) * X^2 + C (inr c : DualNumber A) * X^3))

omit [Algebra ℚ A] in
private theorem two_terms_pow (u v : A) (hv : v * v = 0) (n : ℕ) :
    (C u * X^2 + C v * X^3)^(n+1) =
      C (u^(n+1)) * X^(2*n+2) + C (((n:A)+1) * (u^n*v)) * X^(2*n+3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), ih]
    have hv' : C v ^ 2 = 0 := by rw [sq, ← map_mul,hv,map_zero]
    simp only [Nat.cast_succ, map_mul, map_add, map_one, map_pow, map_natCast]
    linear_combination ((n : A⟦X⟧)+1) * (C u)^n * X^(2*n+6) * hv'

private theorem log_two_terms (u v : A) (hv : v * v = 0) (n i : ℕ) (hi : i ≤ 1) :
    coeff (2*n+2+i) (logOf (1-(C u * X^2 + C v * X^3))) =
      algebraMap ℚ A (-1 / ((n:ℚ)+1)) *
        (if i = 0 then u^(n+1) else ((n:A)+1) * (u^n*v)) := by
  rw [Axis.coeff_log_complement _ (by simp),
    sum_eq_single_of_mem (n+1) (mem_range.mpr (by omega))]
  · rw [two_terms_pow _ _ hv, map_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, Nat.cast_succ]
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero, ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_left rfl, zero_add, ite_eq_right (by omega)]
  · rintro (_|m) _ hm
    · simp
    · rw [two_terms_pow _ _ hv, map_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]

private theorem inv_mul_succ (n : ℕ) :
    algebraMap ℚ A (1 / ((n:ℚ)+1)) * ((n:A)+1) = 1 := by
  rw [← Nat.cast_succ, ← Nat.cast_succ, ← map_natCast (algebraMap ℚ A),
    ← map_mul, div_mul_cancel₀ _ (by positivity), map_one]

theorem dual_even (a b c : A) (n : ℕ) :
    coeff (2*n+2) (dualLog a b c) =
      -inl (algebraMap ℚ A (1/((n:ℚ)+1)) * a^(n+1)) - inr (a^n * b) := by
  rw [dualLog, log_two_terms _ _ (inr_mul_inr A c c) n 0 (by decide),
    ite_eq_left rfl, neg_div, map_neg, ← RingHom.map_rat_algebraMap (inlHom A A)]
  apply TrivSqZeroExt.ext
  · simp only [fst_mul, fst_neg, fst_pow, fst_add, fst_inr, fst_inl, fst_sub, sub_zero,
      add_zero, neg_mul]
    rfl
  · simp only [DualNumber.snd_mul, fst_neg, snd_neg, snd_sub, snd_inl, fst_inl, snd_inr,
      snd_pow, fst_add, fst_inr, add_zero, snd_add, zero_add, nsmul_eq_mul, smul_eq_mul,
      Nat.pred_succ, Nat.cast_succ]
    have hc := inv_mul_succ (A:=A) n
    change -(algebraMap ℚ A (1 / ((n:ℚ)+1))) * (((n:A)+1) * (a^n*b)) +
       -(0:A) * _ = _
    linear_combination -(a^n*b) * hc

theorem dual_odd (a b c : A) (n : ℕ) :
    coeff (2*n+3) (dualLog a b c) = -inr (a^n*c) := by
  rw [dualLog, log_two_terms _ _ (inr_mul_inr A c c) n 1 (by decide),
    ite_eq_right (by omega), neg_div, map_neg, neg_mul, ← mul_assoc, inv_mul_succ,
    one_mul]
  apply congrArg Neg.neg
  apply TrivSqZeroExt.ext
  · simp
  · simp only [DualNumber.snd_mul, fst_pow, fst_add, fst_inl, fst_inr, snd_inr,
      add_zero, mul_zero]

end Turns.ReversalMoment.Cone
