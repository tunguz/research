import Turns.ReversalPolesRHSBridge
import Turns.ReversalPolesRHSColumn
import Turns.ReversalPolesRHSOdd

/-! # The thermal coefficients at the two simultaneous scales

The radial division is performed term by term in a polynomial ring, so
none of the formal parameters is inverted. This yields a statement for
every perturbation order, including those smaller than the bond half-degree.
-/
noncomputable section
namespace Turns.ReversalMixed.RHS
open PowerSeries RepeatDegree

variable {K : Type*} [Field K] [CharZero K] (M B ρ ℓ P E Q : K)

theorem pressure (n : ℕ) (hn : 0<n) :
    (-6 : K⟦X⟧) * (X*C ρ)^n * (MvPolynomial.eval₂Hom C ![X,X*C ρ,X*C ℓ]
      (Raw.column (2:K)⁻¹ M B P E Q n)) =
    (n : K⟦X⟧) * coeff (2*n) (transpose K (projectSeries (logOf (tensor M B ρ ℓ P E Q)))) := by
  have hc := column_eq (2:K)⁻¹ M B P E Q (mul_inv_cancel₀ (by norm_num))
    n hn.ne' C ![X,X*C ρ,X*C ℓ]
  change (X*C ρ)^n * MvPolynomial.eval₂Hom _ _ _ = C (2:K)⁻¹ *
    MvPolynomial.eval₂Hom _ (Reversal.Poles.RepeatWalk.input _ 0 (fun i =>
      (X*C ρ)^Repeated.weight i * _)) _ at hc
  rw [chart_params] at hc
  have he : ∀ k : ℕ, k ≠ 0 →
      (k : K⟦X⟧) * (coeff k (logOf (ReversalTensor.series (point M B ρ ℓ P E Q)))).coeff 0 =
      -6 * MvPolynomial.eval₂Hom (Int.castRingHom K⟦X⟧)
        (point M B ρ ℓ P E Q) (Reversal.T k) := by
    rintro (_|k) hk
    · contradiction
    rw [Nat.cast_succ]
    exact ReversalTensor.coeff_log_series _ k
  have h₂ := he (2*n) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
  have hh := congrArg C (mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0))
  rw [map_mul,map_ofNat,map_one] at hh
  rw [mul_assoc,hc,← log_point,mul_left_comm]
  erw [← h₂]
  rw [← mul_assoc,← mul_assoc,mul_comm _ 2,hh,one_mul]

theorem read (m n : ℕ) :
    coeff n (ct3 (coeff m (logOf (tensor M B ρ ℓ P E Q)))) =
      coeff m (coeff n (transpose K (projectSeries (logOf (tensor M B ρ ℓ P E Q))))) := by
  rw [coeff_transpose,projectSeries,coeff_mk]

theorem pressure_coeff (m n : ℕ) (hn : 0<n) :
    (n : K) * coeff (2*n) (ct3 (coeff m (logOf (tensor M B ρ ℓ P E Q)))) =
      if n ≤ m then -6 * ρ^n * coeff (m-n) (MvPolynomial.eval₂Hom C ![X,X*C ρ,X*C ℓ]
        (Raw.column (2:K)⁻¹ M B P E Q n)) else 0 := by
  rw [read,← coeff_natCast_mul,← pressure _ _ _ _ _ _ _ n hn,
    neg_mul,neg_mul,map_neg, mul_assoc, coeff_ofNat_mul,mul_pow,mul_assoc, coeff_X_pow_mul']
  split <;> simp only [← map_pow,coeff_C_mul,neg_mul,mul_assoc,mul_zero,neg_zero]

theorem odd (m n : ℕ) :
    coeff (2*n+1) (ct3 (coeff m (logOf (tensor M B ρ ℓ P E Q)))) = 0 := by
  rw [read,← log_point,odd_log,map_zero]

theorem zero (m : ℕ) :
    coeff 0 (ct3 (coeff m (logOf (tensor M B ρ ℓ P E Q)))) = 0 := by
  rw [read,← log_point,coeff_zero_eq_constantCoeff_apply,
    constantCoeff_logOf (A:=Walk.Laurent K⟦X⟧) (f:=ReversalTensor.series _)
      (ReversalTensor.constant_series _)]
  simp

end Turns.ReversalMixed.RHS
