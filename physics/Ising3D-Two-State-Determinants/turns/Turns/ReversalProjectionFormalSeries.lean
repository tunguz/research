import Turns.ReversalProjectionFormalPower

/-! # Formal exponential over Laurent coefficients and its parameter support -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Formal
open Finset PowerSeries
open scoped LaurentPolynomial PowerSeries

variable {K : Type*} [NormedField K] (L : Exp → K[T;T⁻¹])

def term (n : ℕ) (d : Exp) :=
    LaurentPolynomial.C (n.factorial : K)⁻¹ * MvPowerSeries.coeff (index d) (params L ^ n)

def series (d : Exp) := ∑ n ∈ range ((index d).degree+1), term L n d

theorem truncate (h : L 0 = 0) (d : Exp) (N : ℕ) (hN : (index d).degree < N) :
    series L d = ∑ n ∈ range N, term L n d := by
  refine sum_subset (range_mono hN) ?_
  intro n _ hn
  rw [term,power_cutoff h d (not_lt.mp (mt mem_range.mpr hn)),mul_zero]

theorem series_one : series L 0 = 1 := by
  simp [series,term,index_zero]

theorem series_zero (hl : ∀ d, constantCoeff (Decay.expand (L d)) = 0) {d : Exp}
    (hd : d ≠ 0) : constantCoeff (Decay.expand (series L d)) = 0 := by
  let ψ : K[T;T⁻¹] →+* K := constantCoeff.comp Decay.expand
  have hz : MvPowerSeries.map ψ (params L) = 0 := by
    ext1 e
    obtain ⟨i,rfl⟩ := index.surjective e
    rw [MvPowerSeries.coeff_map,param_coeff,map_zero]
    exact hl _
  have hi : index d ≠ 0 := fun h => hd (index.injective (h.trans index_zero.symm))
  change ψ (series L d) = 0
  rw [series,map_sum]
  refine sum_eq_zero fun n _ => ?_
  rw [term,map_mul,← MvPowerSeries.coeff_map,map_pow,hz]
  cases n with
  | zero => rw [pow_zero,MvPowerSeries.coeff_one,ite_eq_right hi,mul_zero]
  | succ n => rw [zero_pow (Nat.succ_ne_zero n),map_zero,mul_zero]

theorem expand_term (n : ℕ) (d : Exp) :
    Decay.expand (term L n d) = C (n.factorial : K)⁻¹ *
      Decay.expand (MvPowerSeries.coeff (index d) (params L ^ n)) := by
  rw [term,map_mul,Decay.expand,LaurentPolynomial.eval₂_C]

theorem derivative_zero (d : Exp) : X * derivative (Decay.expand (term L 0 d)) = 0 := by
  rw [expand_term,pow_zero,MvPowerSeries.coeff_one]
  split <;> simp

variable [CharZero K]

theorem step_factorial (n : ℕ) :
    C ((n+1).factorial : K)⁻¹ * (n+1 : K⟦X⟧) = C (n.factorial : K)⁻¹ := by
  rw [← Nat.cast_succ, ← map_natCast C,← map_mul,Nat.factorial_succ,Nat.cast_mul]
  have h : ((n+1:ℕ):K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ h,mul_one]

theorem derivative_term (F : Exp → K[T;T⁻¹])
    (hl : ∀ d, X * derivative (Decay.expand (L d)) = 6 * Decay.expand (F d)) (n : ℕ) (d : Exp) :
    X * derivative (Decay.expand (term L (n+1) d)) =
      6 * ∑ ab ∈ expPairs d, Decay.expand (term L n ab.1) * Decay.expand (F ab.2) := by
  have h := congrArg (MvPowerSeries.coeff (index d)) (eu_pow (params L) n)
  rw [coeff_eu,MvPowerSeries.coeff_C_mul,pair_coeff] at h
  rw [expand_term,Derivation.leibniz,derivative_C,smul_eq_mul,smul_eq_mul,mul_zero,
      add_zero,mul_left_comm,h,← mul_assoc,step_factorial,mul_sum,mul_sum]
  refine sum_congr rfl fun ab _ => ?_
  rw [coeff_eu,param_coeff,hl,MvPowerSeries.coeff_map,expand_term]
  ring

end Turns.Reversal.Straight.Infinity.Formal
