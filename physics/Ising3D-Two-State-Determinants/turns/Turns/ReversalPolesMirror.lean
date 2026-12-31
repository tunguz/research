import Turns.ReversalPolesRHS
import Turns.ReversalPolesSpatialSquare

/-!
# The pressure at fixed perturbation degree is polynomial after reversal

At degree m the bond series contains only even powers up through 2m.
Consequently multiplying by the inverse bond parameter to degree 2m
gives a polynomial in the inverse squared bond parameter. This step
uses only the coefficient bound, including all orders at and beyond m.
-/

noncomputable section
namespace Turns.ReversalMixed.RHS
open PowerSeries RepeatDegree Reversal.Spatial
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K]

def rhs (M B ρ ℓ P E Q : K) (m : ℕ) : K[X] :=
  ∑ b ∈ Finset.range (m+1), Polynomial.C
    (coeff (2*b) (ct3 (coeff m (logOf (tensor M B ρ ℓ P E Q))))) * Polynomial.X^(m-b)

theorem rhs_coeff (M B ρ ℓ P E Q : K) (n N : ℕ) :
    (rhs M B ρ ℓ P E Q (n+N)).coeff N =
      coeff (2*n) (ct3 (coeff (n+N) (logOf (tensor M B ρ ℓ P E Q)))) := by
  rw [rhs,Polynomial.finsetSum_coeff,Finset.sum_eq_single n]
  · simp
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (by omega)]
  · intro hn
    rw [Finset.mem_range] at hn
    omega

omit [CharZero K] in
private theorem expansion (m : ℕ) (G : K⟦X⟧) (ho : ∀ n, coeff (2*n+1) G = 0)
    (hb : ∀ n, m < n → coeff (2*n) G = 0) :
    G = ∑ b ∈ Finset.range (m+1), C (coeff (2*b) G) * X^(2*b) := by
  ext1 j
  rw [map_sum]
  simp only [coeff_C_mul,coeff_X_pow]
  by_cases h : j % 2 = 0
  · have he : j = 2*(j/2) := by omega
    by_cases hh : j/2 ≤ m
    · rw [Finset.sum_eq_single (j/2)]
      · rw [ite_eq_left he,mul_one,← he]
      · intro b _ hne
        rw [ite_eq_right (by omega : j ≠ 2*b),mul_zero]
      · intro hn
        rw [Finset.mem_range] at hn
        omega
    · have hz : coeff j G = 0 := by simpa only [← he] using hb (j/2) (by omega)
      rw [hz]
      symm
      refine Finset.sum_eq_zero fun b hb' => ?_
      rw [Finset.mem_range] at hb'
      rw [ite_eq_right (by omega : j ≠ 2*b), mul_zero]
  · have he : j = 2*(j/2)+1 := by omega
    have hz : coeff j G = 0 := by simpa only [← he] using ho (j/2)
    rw [hz]
    symm
    exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right (by omega : j ≠ 2*b), mul_zero]

omit [CharZero K] in
theorem eval_reversed (m : ℕ) (G : K⟦X⟧) (ho : ∀ n, coeff (2*n+1) G = 0)
    (hb : ∀ n, m < n → coeff (2*n) G = 0) :
    (inv K)^(2*m) * inc K G =
      Polynomial.eval₂ ((f K).comp C) ((inv K)^2)
        (∑ b ∈ Finset.range (m+1), Polynomial.C (coeff (2*b) G) * Polynomial.X^(m-b)) := by
  conv_lhs => rw [expansion m G ho hb]
  rw [map_sum,Finset.mul_sum,Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro b h
  rw [Finset.mem_range] at h
  rw [map_mul,map_pow,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow,
    RingHom.comp_apply,f_C,mul_left_comm,← pow_mul]
  have he : (inv K)^(2*m) = (inv K)^(2*(m-b)) * (inv K)^(2*b) :=
    by rw [← pow_add,show 2*(m-b)+2*b = 2*m by omega]
  rw [he,mul_assoc ((inv K)^_),← mul_pow,mul_comm (inv K),X_inv,one_pow,mul_one]

theorem rhs_eval (M B ρ ℓ P E Q : K) (m : ℕ) :
    (inv K)^(2*m) * inc K (ct3 (coeff m (logOf (tensor M B ρ ℓ P E Q)))) =
      (rhs M B ρ ℓ P E Q m).eval₂ ((f K).comp C) ((inv K)^2) := by
  refine eval_reversed m _ (odd M B ρ ℓ P E Q m) ?_
  intro n hn
  have h := pressure_coeff M B ρ ℓ P E Q m n (by omega)
  rw [ite_eq_right (not_le.mpr hn)] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (by omega))

end Turns.ReversalMixed.RHS
