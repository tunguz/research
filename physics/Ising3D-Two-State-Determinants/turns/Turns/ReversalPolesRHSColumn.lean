import Turns.ReversalPolesMixedRows

/-!
# Evaluation of the normalized mixed columns

The walk over the rationals already gives the lower support bound. Base
change cannot introduce a monomial with a new exponent. In particular
the power removed from the second coordinate in each summand can be
restored before specializing to a ring of power series.
-/

noncomputable section
namespace Turns.ReversalMixed.RHS
open Reversal.Poles.RepeatWalk MvPolynomial

variable {K R : Type*} [CommRing K] [CommRing R]

theorem normalize_eval₂ (n : ℕ) (f : MvPolynomial (Fin 6) K) (y : Fin 6 → Raw.Poly K)
    (h : ∀ d ∈ f.support, n ≤ Finsupp.weight Repeated.weight d)
    (φ : K →+* R) (z : Fin 3 → R) :
    z 1 ^ n * eval₂Hom φ z (Raw.normalize n f y) =
    eval₂Hom φ (fun i => z 1 ^ Repeated.weight i * eval₂Hom φ z (y i)) f := by
  rw [Raw.normalize,map_sum,Finset.mul_sum]
  change _ = eval₂ φ _ f
  rw [eval₂_eq]
  refine Finset.sum_congr rfl ?_
  intro d hd
  simp only [map_mul,eval₂Hom_C,map_pow,eval₂Hom_X',Finsupp.prod,map_prod,mul_pow,
    Finset.prod_mul_distrib,← pow_mul,Finset.prod_pow_eq_pow_sum]
  have he : z 1 ^ (∑ i ∈ d.support, Repeated.weight i * d i) =
      z 1 ^ n * z 1 ^ (Finsupp.weight Repeated.weight d - n) := by
    rw [← pow_add,Nat.add_sub_of_le (h _ hd),Finsupp.weight_apply,Finsupp.sum]
    simp only [smul_eq_mul,Nat.mul_comm]
  rw [he]
  ring

theorem map_normalize (φ : K →+* R) (n : ℕ) (f : MvPolynomial (Fin 6) K)
    (y : Fin 6 → Raw.Poly K) :
    MvPolynomial.map φ (Raw.normalize n f y) =
      Raw.normalize n (MvPolynomial.map φ f) (MvPolynomial.map φ ∘ y) := by
  rw [Raw.normalize,map_sum,Raw.normalize]
  simp only [map_mul,map_C,map_pow,map_X,Finsupp.prod,map_prod,Function.comp_apply]
  simp_rw [← coeff_map φ f]
  symm
  apply Finset.sum_subset (support_map_subset φ f)
  intro d _ hd
  rw [notMem_support_iff.mp hd,map_zero,zero_mul,zero_mul]

theorem map_chart (φ : K →+* R) (v M B P E Q : K) :
    MvPolynomial.map φ ∘ Raw.chart v M B P E Q =
      Raw.chart (φ v) (φ M) (φ B) (φ P) (φ E) (φ Q) := by
  funext i
  fin_cases i <;> simp [Raw.chart]

theorem map_column (φ : K →+* R) (v M B P E Q : K) (n : ℕ) :
    MvPolynomial.map φ (Raw.column v M B P E Q n) =
      Raw.column (φ v) (φ M) (φ B) (φ P) (φ E) (φ Q) n := by
  rw [Raw.column,map_mul,map_C,map_normalize,map_chart,← Polynomial.coeff_map,
    map_integral_apply,Raw.column]

variable [Algebra ℚ K]

theorem weight_bound {v : K} (hv : 2*v = 1) (n : ℕ) :
    ∀ d ∈ ((integral v n).coeff 0).support, n ≤ Finsupp.weight Repeated.weight d := by
  have hhalf : algebraMap ℚ K ((2:ℚ)⁻¹) = v := by
    have h : 2 * algebraMap ℚ K ((2:ℚ)⁻¹) = 1 := by
      rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
      norm_num
    linear_combination v*h - algebraMap ℚ K ((2:ℚ)⁻¹)*hv
  intro d hd
  apply tensorWalk.weights (K:=ℚ) n d
  rw [W,mem_support_iff]
  rw [← hhalf,← map_integral_apply,Polynomial.coeff_map,mem_support_iff,coeff_map] at hd
  exact fun hz => hd (by rw [hz,map_zero])

theorem column_eq (v M B P E Q : K) (hv : 2*v = 1) (n : ℕ) (hn : n ≠ 0)
    {R : Type*} [CommRing R] (φ : K →+* R) (z : Fin 3 → R) :
    z 1 ^ n * eval₂Hom φ z (Raw.column v M B P E Q n) =
      φ v * eval₂Hom (Int.castRingHom R)
        (input (φ v) 0 (fun i => z 1 ^ Repeated.weight i *
          eval₂Hom φ z (Raw.chart v M B P E Q i))) (Reversal.T (2*n)) := by
  rw [Raw.column,map_mul,eval₂Hom_C,mul_left_comm,normalize_eval₂ _ _ _ (weight_bound hv n)]
  let ψ := eval₂Hom φ (fun i => z 1 ^ Repeated.weight i * eval₂Hom φ z (Raw.chart v M B P E Q i))
  have he := map_integral v n hn (Polynomial.eval₂RingHom ψ 0)
  simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_at_zero,Polynomial.coeff_C_zero,
    Polynomial.coeff_X_zero,map_zero,ψ,eval₂Hom_C,eval₂Hom_X'] at he
  rw [he]

end Turns.ReversalMixed.RHS
