import Turns.ReversalProjectionProject

/-! # The high polynomial part of the second straight scale

Taking the coefficient n−j erases all Laurent monomials with negative
exponent because they start in order strictly larger than n. For the
remaining exponents the reflected binomial weights are exact, including
when the requested order exceeds the degree of the monomial.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Transform
open Finset PowerSeries
open scoped LaurentPolynomial

variable {K R : Type*} [NormedField K] [CommRing R]
    (φ : K →+* R) (x : Rˣ) {n j : ℕ}

private theorem reflected (k : ℕ) (hk : k ≤ n) (hj : j ≤ n) :
    coeff (n-j) ((X - C x.val)^k * X^(n-k)) =
      φ (coeff j ((1 - X : K⟦X⟧)^k)) * x.val^j := by
  rw [sub_eq_neg_add, sub_eq_neg_add, add_pow, add_pow, sum_mul, map_sum, map_sum,
    map_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show (-C x.val)^i * X^(k-i) * (k.choose i : R⟦X⟧) * X^(n-k) =
      C ((-x.val)^i) * X^(n-i) * (k.choose i : R⟦X⟧) by
        rw [map_pow,map_neg,show n-i = k-i + (n-k) by omega,pow_add]
        ring]
  rw [one_pow,mul_one,coeff_mul_natCast,coeff_C_mul,coeff_X_pow,coeff_mul_natCast,
    show (-X : K⟦X⟧)^i = C ((-1:K)^i) * X^i by
      rw [map_pow,map_neg,map_one,← mul_pow,neg_one_mul],
    coeff_C_mul,coeff_X_pow]
  by_cases hji : j = i
  · subst j
    simp only [ite_true, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [show -x.val = (-1:R) * x.val by ring, mul_pow]
    ring
  · simp [hji,show n-j ≠ n-i by omega]

private theorem reg_single (k : ℤ) (a : K) :
    regular (AddMonoidAlgebra.single k a) =
      if 0 ≤ k then AddMonoidAlgebra.single k a else 0 := by
  apply LaurentPolynomial.ext
  intro i
  rw [reg_coeff]
  by_cases h : k = i
  · subst i
    split <;> simp
  · split_ifs <;> simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem lift_high_single (k : ℤ) (a : K) (hk : k ≤ n) (hj : j ≤ n) :
    coeff (n-j) (lift φ x n (AddMonoidAlgebra.single k a)) =
      φ (coeff j (Decay.expand (regular (AddMonoidAlgebra.single k a)))) * x.val^j := by
  rw [lift_single,reg_single]
  by_cases h : 0 ≤ k
  · lift k to ℕ using h
    rw [ite_eq_left (Int.natCast_nonneg _), zpow_natCast, Units.val_pow_eq_pow_val,
      units_val, Int.toNat_sub, LaurentPolynomial.single_eq_C_mul_T, Decay.expand,
      LaurentPolynomial.eval₂_C_mul_T_n, mul_assoc, coeff_C_mul,coeff_C_mul,
      reflected φ x k (by omega) hj,map_mul,mul_assoc]
    rfl
  · rw [ite_eq_right h,coeff_mul_X_pow',ite_eq_right (by omega),map_zero,map_zero,
      map_zero,zero_mul]

/-- Coefficient extraction under the projective transformation. -/
theorem lift_high (f : K[T;T⁻¹]) (h : Jet.Cut n f) (hj : j ≤ n) :
    coeff (n-j) (lift φ x n f) =
      φ (coeff j (Decay.expand (regular f))) * x.val^j := by
  rw [reconstruct f]
  simp only [regular, map_sum, sum_mul]
  refine sum_congr rfl fun k hk => lift_high_single φ x k (f.coeff k) ?_ hj
  exact le_of_not_gt fun he => Finsupp.mem_support_iff.mp hk (h k he)

end Turns.Reversal.Straight.Infinity.Jet.Transform
