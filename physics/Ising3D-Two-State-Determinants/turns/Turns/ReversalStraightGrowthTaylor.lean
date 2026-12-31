import Turns.ReversalStraightGrowthRows
import Turns.DecayDerivative

/-!
# Reading the windows entirely in the original Taylor variable

The comparison can be made before differentiating or removing a principal
part. Equality of regular Taylor coefficients is sufficient. The clearing
power may depend freely on the parameter exponent and the chosen window.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial PowerSeries
open PowerSeries Finset Decay

variable {K : Type*} [CommRing K]

theorem expand_Y : Decay.expand (Y K) = X := by
  rw [Y,map_sub,map_one,Decay.expand,LaurentPolynomial.eval₂_T,zpow_one]
  exact sub_sub_cancel 1 X

theorem expand_const (a : K) : Decay.expand (LaurentPolynomial.C a) = C a :=
  LaurentPolynomial.eval₂_C _ _ _

theorem expand_euler (x : K[T;T⁻¹]) :
    Decay.expand (euler x) = X * derivative (Decay.expand x) := by
  obtain ⟨q,hq,hc⟩ := exists_euler x
  have hs : q = ∑ i ∈ x.coeff.support,
      LaurentPolynomial.C ((i:K)*x.coeff i) * LaurentPolynomial.T i := by
    refine LaurentPolynomial.ext fun j => ?_
    simp only [← LaurentPolynomial.single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,
      Finset.sum_apply',AddMonoidAlgebra.coeff_single,Finsupp.single_apply,hc]
    rw [sum_ite_eq']
    split
    · rfl
    · rename_i hj
      rw [Finsupp.notMem_support_iff.mp hj,mul_zero]
  have he : euler x = q - q * LaurentPolynomial.T (-1) := by
    rw [hs,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sub,LaurentPolynomial.mul_T_assoc,show j-1 = j + -1 by rfl]
  have ht : (X-1) * Decay.expand (LaurentPolynomial.T (-1) : K[T;T⁻¹]) = -1 := by
    have h : Decay.expand (LaurentPolynomial.T 1 : K[T;T⁻¹]) = 1-X := by
      rw [Decay.expand,LaurentPolynomial.eval₂_T,zpow_one]; rfl
    rw [← neg_sub,← h,neg_mul,← map_mul,← LaurentPolynomial.T_add,add_neg_cancel,
      LaurentPolynomial.T_zero,map_one]
  rw [he,map_sub,map_mul,hq,mul_right_comm (X-1),ht]
  ring

theorem coeff_euler (x : K[T;T⁻¹]) (n : ℕ) :
    coeff n (Decay.expand (euler x)) = (n:K) * coeff n (Decay.expand x) := by
  rw [expand_euler]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem remove_low (a b : K[T;T⁻¹]) (k : ℕ)
    (h : ∀ n, coeff n (Decay.expand a) = coeff (n+k) (Decay.expand b)) :
    a * Y K ^ k = b -
      ∑ i ∈ range k, LaurentPolynomial.C (coeff i (Decay.expand b)) * Y K ^ i := by
  apply expand_injective
  simp only [map_mul,map_pow,map_sum,map_sub,expand_const,expand_Y]
  ext1 j
  rw [map_sub,map_sum,coeff_mul_X_pow']
  simp only [coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  by_cases hj : k ≤ j
  · rw [ite_eq_left hj,ite_eq_right (not_lt.mpr hj),sub_zero,h,Nat.sub_add_cancel hj]
  · rw [ite_eq_right hj,ite_eq_left (lt_of_not_ge hj),sub_self]

variable {K : Type*} [NormedField K] [CharZero K]

theorem coeff_divided (d : Exp) (N n : ℕ) :
    coeff (n + depth K d N) (Decay.expand (divided K d N)) =
      (n:K)/6 * coeff (n + depth K d N) (Decay.expand (numerator K d N)) := by
  simp only [divided,map_mul,map_sub,expand_const,coeff_C_mul,coeff_euler,Nat.cast_add]
  rw [show algebraMap ℚ K (1/6) = 1 / 6 by norm_num]
  ring

/-- Comparison of the original expansion with a single window per
monomial. Coefficients are taken in Y at zero. -/
def Taylor (f : Exp → K[T;T⁻¹]) : Prop :=
  ∀ d, ∃ N : ℕ, ∀ n : ℕ, coeff n (Decay.expand (f d)) =
    (n:K)/6 * coeff (n + depth K d N) (Decay.expand (numerator K d N))

theorem Taylor.windows {f : Exp → K[T;T⁻¹]} (h : Taylor f) : Windows f := by
  intro d
  obtain ⟨N,hN⟩ := h d
  exact ⟨N,_,remove_low _ _ _ (fun n => (hN n).trans (coeff_divided d N n).symm)⟩

theorem Taylor.growth {f : Exp → K[T;T⁻¹]} (h : Taylor f) : Growth f :=
  h.windows.growth

end Turns.Reversal.Straight.Infinity.Jet
