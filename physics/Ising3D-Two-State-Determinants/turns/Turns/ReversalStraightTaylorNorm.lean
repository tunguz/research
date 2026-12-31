import Turns.ReversalStraightTaylorNormBase

/-! # The Euler identity for the normalized norm at every monomial

First restore the n discarded radial powers of degree n. The restoration
agrees on both sides of the convolution. Cancellation in the polynomial
domain is performed only after comparing every specialization.
-/
noncomputable section
namespace Turns.Reversal.Straight.Taylor

open Poles Poles.RepeatWalk ReversalMixed PowerSeries

variable {K : Type*} [NormedField K] [CharZero K]

omit [CharZero K] in
private theorem V_succ (p : Fin 9 → K) (n : ℕ) :
    coeff (n+1) (LaurentNorm.V (ReversalTensor.series p)) =
      -6 * MvPolynomial.eval₂Hom (Int.castRingHom K) p (Reversal.T (n+1)) := by
  rw [LaurentNorm.V,← pow_one X,coeff_X_pow_mul,coeff_mk,ReversalTensor.ghost_series]
  rfl

omit [CharZero K] in
private theorem V_odd (p : Fin 9 → K) (n : ℕ) :
    coeff (2*n+1) (LaurentNorm.V (ReversalTensor.series p)) = 0 := by
  rw [V_succ,Reversal.T_odd _ (by omega),map_zero,mul_zero]

theorem eval_poly_mul_V (a : Point K) (n : ℕ) :
    coeff n (C (2:K)⁻¹ * halve
      (LaurentNorm.V (ReversalTensor.series (input (2:K)⁻¹ 0 (normParams a))))) =
      6 * (a 5 ^ n * MvPolynomial.eval a (poly (2:K)⁻¹ n)) := by
  rw [coeff_C_mul,coeff_halve]
  by_cases hn : n = 0
  · simp [hn,LaurentNorm.V,poly]
  have hv : ∀ k : ℕ, k ≠ 0 → ∀ p : Fin 9 → K,
      coeff k (LaurentNorm.V (ReversalTensor.series p)) =
        -6 * MvPolynomial.eval₂Hom (Int.castRingHom K) p (Reversal.T k) := by
    rintro (_|k) hk
    · contradiction
    exact fun p => V_succ p k
  have he := RHS.column_eq (2:K)⁻¹ 1 (a 3) (a 0) (a 1) (a 4)
    (mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0)) n hn (RingHom.id K) ![1,a 5,a 2-2*a 4]
  change a 5 ^ n * MvPolynomial.eval ![1,a 5,a 2-2*a 4]
      (Raw.column (2:K)⁻¹ 1 (a 3) (a 0) (a 1) (a 4) n) =
    (2:K)⁻¹ * MvPolynomial.eval₂Hom (Int.castRingHom K)
      (input (2:K)⁻¹ 0 (normParams a)) (Reversal.T (2*n)) at he
  rw [hv _ (by omega),eval_poly _ n hn,mul_neg,he]
  ring

theorem normPoly_derivative (n : ℕ) :
    (n : K) • normPoly (2:K)⁻¹ n =
      6 * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, normPoly (2:K)⁻¹ ij.1 * poly (2:K)⁻¹ ij.2 := by
  apply mul_left_cancel₀ (pow_ne_zero n
    (MvPolynomial.X_ne_zero (5 : Fin 6) : (MvPolynomial.X 5 : MvPolynomial (Fin 6) K) ≠ 0))
  apply MvPolynomial.funext
  intro a
  let p := input (2:K)⁻¹ 0 (normParams a)
  have hu := halve_derivative (V_odd p)
    (LaurentNorm.solves (ReversalTensor.constant_series p)).eq
  rw [mul_comm] at hu
  have hd := congrArg (coeff n) hu.symm
  rw [Ising3D.coeff_X_mul_derivative,coeff_mul,coeff_halve] at hd
  rw [map_mul,map_mul,map_pow,MvPolynomial.eval_X,map_mul,map_ofNat,map_sum,
    Nat.cast_smul_eq_nsmul,map_nsmul,nsmul_eq_mul]
  rw [mul_left_comm,eval_normPoly_mul]
  refine hd.trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  change i+j=n at hij
  change coeff i (halve (normPoint (2:K)⁻¹ (normParams a))) *
    coeff j (C (2:K)⁻¹ * halve
      (LaurentNorm.V (ReversalTensor.series (input (2:K)⁻¹ 0 (normParams a))))) = _
  rw [coeff_halve,←eval_normPoly_mul,eval_poly_mul_V,map_mul,←hij,pow_add]
  ring

end Turns.Reversal.Straight.Taylor
