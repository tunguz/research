import Turns.ReversalStraightTransfer

/-!
# Leading coefficients in the straight chart

A bound on the polynomial truncation still controls all positive exponents
of a Laurent polynomial. At the sum of two nonnegative bounds the full
Laurent convolution has only one possible contribution, even if one of
the bounds is zero or the leading coefficient vanishes.
-/
namespace Turns.Reversal.Straight.Infinity
open scoped LaurentPolynomial PowerSeries

variable {K : Type*} [NormedField K]

theorem coeff_above {f : K[T;T⁻¹]} {n : ℕ}
    (hf : (LaurentPolynomial.trunc f).natDegree ≤ n)
    {k : ℤ} (hk : (n:ℤ) < k) : f.coeff k = 0 := by
  lift k to ℕ using (by omega : 0 ≤ k)
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.mp hf k (by omega)

theorem coeff_top_mul {f g : K[T;T⁻¹]} {i j : ℕ}
    (hf : (LaurentPolynomial.trunc f).natDegree ≤ i)
    (hg : (LaurentPolynomial.trunc g).natDegree ≤ j) :
    (f*g).coeff ((i:ℤ)+j) = f.coeff (i:ℤ) * g.coeff (j:ℤ) := by
  rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum,Finset.sum_eq_single (i:ℤ)]
  · rw [Finsupp.sum,Finset.sum_eq_single (j:ℤ)]
    · simp
    · intro b _ hb
      exact ite_eq_right (by omega)
    · intro hb
      simp [Finsupp.notMem_support_iff.mp hb]
  · intro a ha hai
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b hb => ite_eq_right ?_
    have hu : a ≤ (i:ℤ) := le_of_not_gt fun e =>
      Finsupp.mem_support_iff.mp ha (coeff_above hf e)
    have hv : b ≤ (j:ℤ) := le_of_not_gt fun e =>
      Finsupp.mem_support_iff.mp hb (coeff_above hg e)
    omega
  · intro ha
    simp [Finsupp.notMem_support_iff.mp ha]

theorem degree_mul {f g : K[T;T⁻¹]} {i j : ℕ}
    (hf : (LaurentPolynomial.trunc f).natDegree ≤ i)
    (hg : (LaurentPolynomial.trunc g).natDegree ≤ j) :
    (LaurentPolynomial.trunc (f*g)).natDegree ≤ i+j := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  change (f*g).coeff (k:ℤ) = 0
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ite_eq_right ?_
  have hu : a ≤ (i:ℤ) := le_of_not_gt fun e =>
    Finsupp.mem_support_iff.mp ha (coeff_above hf e)
  have hv : b ≤ (j:ℤ) := le_of_not_gt fun e =>
    Finsupp.mem_support_iff.mp hb (coeff_above hg e)
  omega

end Turns.Reversal.Straight.Infinity
