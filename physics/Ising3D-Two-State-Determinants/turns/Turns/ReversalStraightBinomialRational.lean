import Turns.ReversalRepeatStrict
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Rational norms at the prime three

Under any ultrametric norm with ‖3‖ < 1, rational elements have norm
determined by their ternary valuation. Only the rational subfield needs
this description. The ambient field may have a dense value group.
-/

namespace Turns.Reversal.Straight
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] {Q : ℚ}

omit [CharZero K] in
private theorem nat_norm_unit (h₃ : ‖(3 : K)‖ < 1) {n : ℕ} (hn : ¬ 3 ∣ n) :
    ‖(n : K)‖ = 1 := by
  have hn' : ¬ (3 : ℤ) ∣ (n : ℤ) := fun h => hn (Int.natCast_dvd_natCast.mp h)
  simpa only [Int.cast_natCast] using Repeated.norm_int_unit h₃ hn'

omit [CharZero K] in
private theorem nat_norm_val (h₃ : ‖(3 : K)‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : K)‖ = ‖(3 : K)‖ ^ (multiplicity 3 n) := by
  have hd := nat_norm_unit h₃ (Nat.not_dvd_ordCompl Nat.prime_three hn)
  have hh := congrArg (fun k : ℕ => ‖(k : K)‖) (Nat.ordProj_mul_ordCompl_eq_self n 3)
  rw [Nat.cast_mul,norm_mul,hd,mul_one,Nat.cast_pow,norm_pow] at hh
  simpa [Nat.factorization_def _ Nat.prime_three] using hh.symm

theorem rational_val (h₃ : ‖(3 : K)‖ < 1) (hQ : Q ≠ 0) :
    ‖(Q : K)‖ = ‖(3 : K)‖ ^ (padicValRat 3 Q) := by
  have hn : Q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hQ)
  have hne : ‖(3 : K)‖ ≠ 0 := norm_ne_zero_iff.mpr (by norm_num)
  rw [Rat.cast_def,norm_div,← norm_natAbs,nat_norm_val h₃ hn,nat_norm_val h₃ Q.den_nz,
    padicValRat_def,zpow_sub₀ hne,zpow_natCast,zpow_natCast,padicValInt]

end Turns.Reversal.Straight
