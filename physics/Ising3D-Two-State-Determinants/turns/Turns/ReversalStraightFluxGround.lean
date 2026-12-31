import Turns.ReversalStraightFluxProject
import Turns.ReversalStraightFluxRaw
import Turns.ReversalStraightFluxTruncateDef

/-! # The ground logarithm contributes no projected coefficient

For m positive the first phase is active and the ground polynomial contains
no negative power of that phase. For m zero its entire logarithm vanishes.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset MvPolynomial
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

theorem frontCoeff_no_inverse {m : ℕ} (hm : 0 < m) (d : Exp) (n : ℕ) {f : Ring K}
    (hf : zi 0 ∉ f.vars) : frontCoeff m d n f = 0 := by
  have hz (k : ℕ) : projected k m d f = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun r _ => ?_
    have hneg := MvPolynomial.mem_support_notMem_vars_zero (f := f) (x := u) hu hf
    have h₀ : phaseWeight m u r 0 = 0 := by
      have h₁ : (0 : Fin 3).val < m := hm
      rw [phaseWeight,ite_eq_left h₁,ProjectionMoments.Pole.weight,
        ProjectionMoments.Pole.sign,ite_eq_left h₁,hneg,Nat.cast_zero,sub_zero,
        ite_eq_right (not_lt.mpr (Int.natCast_nonneg _)),zero_mul]
    have hprod : (∏ j, phaseWeight m u r j) = 0 := prod_eq_zero (mem_univ 0) h₀
    rw [projTerm]
    split
    · rw [hprod, Int.cast_zero,map_zero,zero_mul]
    · rfl
  rw [frontCoeff,hz,map_zero,map_zero]

variable [Algebra ℚ K]

private theorem partial_vars (N : ℕ) (f : Ring K) :
    (partialLog N f).vars ⊆ f.vars := by
  intro i hi
  rw [partialLog] at hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (vars_sum_subset _ _ hi)
  have h₁ := mem_union.mp (vars_mul _ _ hj)
  have h₂ := vars_pow _ _ (h₁.resolve_left (by rw [vars_C]; exact notMem_empty _))
  exact (mem_union.mp (vars_sub_subset _ h₂)).resolve_left (by simp)

omit [Algebra ℚ K] in
private theorem ground_vars [Nontrivial K] (m : ℕ) : zi 0 ∉ (ground K m).vars := by
  have hf (j : Fin 3) : zi 0 ∉ (factorAt K m j).vars := by
    rw [factorAt]
    split
    · intro h
      have ha := mem_union.mp (vars_add_subset _ _ h)
      rcases ha with ha|ha
      · have hb := vars_sub_subset _ ha
        simp at hb
      · have hb := vars_mul _ _ ha
        have hne : zi 0 ≠ vi j := by unfold zi vi; exact Fin.ne_of_val_ne (by simp; omega)
        simp [hne] at hb
    · simp
  rw [ground]
  intro h
  have h₁ := (mem_union.mp (vars_mul _ _ h)).resolve_right (hf 2)
  exact (mem_union.mp (vars_mul _ _ h₁)).elim (hf 0) (hf 1)

theorem frontCoeff_ground (m n N : ℕ) (d : Exp) :
    frontCoeff m d n (partialLog N (ground K m)) = 0 := by
  nontriviality K
  rcases m with _|m
  · have h : ground K 0 = 1 := by simp [ground,factorAt]
    have h' : partialLog N (1 : Ring K) = 0 := by
      unfold partialLog
      refine sum_eq_zero fun j _ => ?_
      rw [sub_self,zero_pow (by omega),mul_zero]
    rw [h,h']
    rw [frontCoeff,projected]
    simp only [AddMonoidAlgebra.coeff_zero,Finsupp.support_zero,sum_empty,map_zero]
  · exact frontCoeff_no_inverse (Nat.succ_pos m) d n (fun hi => ground_vars _ (partial_vars _ _ hi))

end Turns.Reversal.Straight.Infinity.Jet
