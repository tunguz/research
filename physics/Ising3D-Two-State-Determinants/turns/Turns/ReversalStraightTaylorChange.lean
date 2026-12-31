import Turns.ReversalStraightTaylorCanon
import Turns.ReversalStraightTaylorChangeIndex
import Turns.ReversalStraightTaylorChangeShift

/-!
# Changing inactive axes before taking a regular Taylor coefficient

The coefficient of a substituted phase monomial is a sum over three
independent bivariate supports. For each choice of exponents, translate
the moment indices by the powers of parameter 5. The translated
Taylor degree is independent of the choice, so all three moment sums
factor and the inactive window identities apply.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

namespace Change

private theorem front_sum {ι : Type*} (m : ℕ) (d : Exp) (n : ℕ) (s : Finset ι) (f : ι → Ring K) :
    frontCoeff m d n (∑ i ∈ s, f i) = ∑ i ∈ s, frontCoeff m d n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frontCoeff,projected]
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, frontCoeff_add, ih]

private theorem inside (u : Index) (r : Extra) : r ∈ window (index u r) := by
  rw [window,mem_Iic]
  intro j
  change r j ≤ u 5 + ∑ i, r i
  exact (single_le_sum (f:=r) (fun i _ => Nat.zero_le _) (mem_univ j)).trans
    (Nat.le_add_left _ _)

private theorem outside (m N : ℕ) (u : Index) (q : Pairs) (r : Extra) (h : ¬ bump m q ≤ r) :
    (∏ j, factor K m N u j (q j) * readAxis K m u j (r j) (q j)) = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ j, bump m q j ≤ r j from h)
  refine prod_eq_zero (mem_univ j) ?_
  rw [bump] at hj
  split at hj
  · exact (hj (Nat.zero_le _)).elim
  · rename_i h'
    rw [readAxis,ite_eq_right h',ite_eq_right (fun h'' => hj h''.1),mul_zero]

private theorem shifted (m : ℕ) (d : Exp) (n N : ℕ) (u : Index) (q : Pairs) (a : K[T;T⁻¹]) :
    frontCoeff m d n (MvPolynomial.monomial (total m u q)
      (LaurentPolynomial.C (∏ j, factor K m N u j (q j)) * a)) =
    ∑ r ∈ window d, if index u r = d then
      (∏ j, factor K m N u j (q j) * readAxis K m u j (r j) (q j)) *
       PowerSeries.coeff (n + u 6 + ∑ j, r j) (Decay.expand a) else 0 := by
  rw [frontCoeff_monomial_shift]
  refine sum_shift_window d (bump m q) _ _ ?_ ?_ ?_
  · intro r
    rw [total_index]
    split
    · have he : (∏ j, readAxis K m u j ((r + bump m q) j) (q j)) =
          ((∏ j, phaseWeight m (total m u q) r j : ℤ) : K) := by
        rw [Int.cast_prod]
        exact prod_congr rfl fun j _ => (total_weight m u q K r j).symm
      rw [prod_mul_distrib,he]
      by_cases h : (∏ j, phaseWeight m (total m u q) r j) = 0
      · rw [h,Int.cast_zero,zero_mul,mul_zero,zero_mul]
      have hw := sum_wave m u q r h
      have hc := count m r
      have hy : waveCount m r ≤ n + (total m u q 6 + activeCount m r) := by
        rw [total_six]; omega
      have ht : n + (total m u q 6 + activeCount m r) - waveCount m r =
          n + u 6 + ∑ j, (r + bump m q) j := by
        rw [total_six]
        simp only [Pi.add_apply,sum_add_distrib]
        omega
      rw [ite_eq_left hy,ht,map_mul,expand_const,PowerSeries.coeff_C_mul,
        mul_left_comm,← mul_assoc]
    · rfl
  · intro r hr
    have h : index u (r + bump m q) ≠ d := fun he => hr (he ▸ inside u (r + bump m q))
    rw [total_index,ite_eq_right h]
  · intro r hr
    rw [outside m N u q r hr, zero_mul, ite_self]

end Change

open Change in
theorem frontCoeff_inactiveSub_monomial (m : ℕ) (d : Exp) (n N : ℕ)
    (u : Index) (a : K[T;T⁻¹]) (hu : ∀ j, u (wi j) = 0) (hN : 2*d 5 < N) :
    frontCoeff m d n (inactiveSub K m N (MvPolynomial.monomial u a)) = canon m d n u a := by
  rw [expand_inactiveSub K m N u a hu, front_sum]
  simp only [shifted]
  rw [sum_comm,canon]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_ite_irrel,sum_const_zero,← sum_mul,← prod_univ_sum (choices K m N u)
    (fun j q => factor K m N u j q * readAxis K m u j (r j) q)]
  have hr' : ∀ j, r j ≤ d 5 := mem_Iic.mp hr
  have h (j : Fin 3) := sum_axis K m N u j (r j) (by have := hr' j; omega)
  simp only [h]

end Turns.Reversal.Straight.Infinity.Jet
