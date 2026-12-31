import Turns.CycleTraceWeight

/-!
# Extremal Laurent coefficients for arbitrary marked words

The highest possible pole is the sum of the individual bounds. When no
slow-straight parameter occurs and the first letter is active, each extremal
coefficient is an ordinary central binomial coefficient or the difference of
two such coefficients on the marked axis.
-/

noncomputable section
namespace Turns.Leading.TraceWord
open scoped Polynomial LaurentPolynomial PowerSeries
open Finset

variable {n : ℕ}

theorem slowPart_constant (m i : ℕ) :
    Polynomial.constantCoeff ((slowPart false m 0).coeff i) =
      if i = m then (-1:ℤ)^m else 0 := by
  rw [← Polynomial.coeff_map]
  have hv : PowerSeries.constantCoeff slowV = -(Polynomial.C (Polynomial.X : ℤ[X])) - Polynomial.X := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, slowV, PowerSeries.coeff_mk,
      CyclicRays.coeffV, CyclicRays.pairPower]
    ring
  rw [slowPart, ite_eq_right (by decide : ¬ false = true),
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hv, Polynomial.map_pow]
  have he : Polynomial.map (Polynomial.constantCoeff : ℤ[X] →+* ℤ)
      (-(Polynomial.C (Polynomial.X : ℤ[X])) - Polynomial.X) = -(Polynomial.X : ℤ[X]) := by
    simp
  rw [he, neg_pow, Polynomial.coeff_mul, sum_eq_single (0,i)]
  · simp [Polynomial.coeff_X_pow, ← Polynomial.constantCoeff_apply]
  · rintro ⟨r,s⟩ h heq
    have hr : r ≠ 0 := by
      simp at h heq
      omega
    rw [show ((-1:ℤ[X])^m) = Polynomial.C ((-1:ℤ)^m) by simp, Polynomial.coeff_C,
      ite_eq_right hr, zero_mul]
  · simp

lemma top_axis (w : Word n) (j : Fin 3) (h : slowRoot w j = false) :
    (axisKernel w j 0).coeff (-(bound w j : ℤ)) =
      (-1 : ℤ) ^ b w j * (axisPart (fastRoot w j) (a w j) (b w j)).coeff (-(bound w j : ℤ)) := by
  rw [axisKernel, h, top_integrate _ _ _ (axisBound w j)]
  rw [sum_eq_single (b w j)]
  · rw [slowPart_constant, ite_eq_left rfl]
  · intro i _ hi
    rw [slowPart_constant, ite_eq_right hi, zero_mul]
  · intro hn
    rw [Polynomial.notMem_support_iff.mp hn, map_zero, zero_mul]

def topFactor (dagger : Bool) (n m : ℕ) : ℤ :=
  if n = 0 then (-1)^m * ((2*m).choose m : ℤ)
  else if m = 0 then
    if dagger then (axisNumerator (n+1) : ℤ) - 2 * axisNumerator n else axisNumerator n
  else 0

theorem topFactor_eq (w : Word n) (j : Fin 3) (h : slowRoot w j = false) :
    (axisKernel w j 0).coeff (-(bound w j : ℤ)) =
    topFactor (fastRoot w j) (a w j) (b w j) := by
  rw [top_axis w j h]
  unfold axisPart bound topFactor
  by_cases hR : fastRoot w j = true
  · have hp := fastRoot_pos hR
    rw [hR, Bool.toNat_true, show a w j - 1 + 1 = a w j by omega,
      ite_eq_left rfl, axisCTDeriv_top _ _ _ hp]
    simp only [hp.ne', ite_false, ite_true]
    split
    next he => simp [he]
    next => simp
  · rw [Bool.eq_false_iff.mpr hR, Bool.toNat_false, add_zero]
    simp only [Bool.false_eq_true, ite_false]
    by_cases ha : a w j = 0
    · rw [ha]
      simp only [Nat.zero_sub, Nat.cast_zero, neg_zero, axisCT_zero, ite_true]
    · rw [ite_eq_right ha, axisCT_top _ _ _ (by omega)]
      split
      next he => simp [he]
      next => simp

def pole (w : Word n) := poleBound (activeWord (active w) (axis ∘ w))

theorem a_visits (w : Word n) (j : Fin 3) :
    visits (activeWord (active w) (axis ∘ w)) j = a w j := by
  unfold visits a
  refine card_bij (fun i _ => ((active w).equivFin.symm i).val) ?_ ?_ ?_
  · intro i hi
    have hc := ((active w).equivFin.symm i).property
    replace hc := (mem_filter.mp hc).2
    have hh := (mem_filter.mp hi).2
    change axis (w ((active w).equivFin.symm i).val) = j at hh
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    cases he : w ((active w).equivFin.symm i).val <;> simp [he, axis] at hh hc ⊢
    exact hh
  · intro i _ i' _ he
    exact (active w).equivFin.symm.injective (Subtype.ext he)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    have h : i ∈ active w := by simp [active, hi]
    refine ⟨(active w).equivFin ⟨i,h⟩, ?_, by simp⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simp [activeWord, hi, axis]

theorem sum_bound (w : Word n) :
    ∑ j, bound w j = pole w + (w 0).isLeft.toNat := by
  simp only [bound, sum_add_distrib, pole, poleBound, a_visits]
  congr 1
  cases he : w 0 with
  | inl j => fin_cases j <;> simp [fastRoot, he, Fin.sum_univ_succ]
  | inr j => simp [fastRoot, he]

theorem pole_of_coeff (i : Index) (k : ℕ)
    (h : (kernel i).coeff (-((k+1:ℕ) : ℤ)) ≠ 0) :
    k ≤ pole i.2.1.val ∧ (k = pole i.2.1.val → (i.2.1.val 0).isLeft) := by
  have he := (kernelBound i).1.mem (Finsupp.mem_support_iff.mpr h)
  rw [← Nat.cast_sum, sum_bound] at he
  cases hr : (i.2.1.val 0).isLeft <;> simp [hr] at he ⊢ <;> omega

theorem top_word (w : Rooted n) (h : (w.val 0).isLeft) :
    (kernel ⟨n,w,0⟩).coeff (-((pole w.val + 1 : ℕ) : ℤ)) =
      ∏ j, topFactor (fastRoot w.val j) (a w.val j) (b w.val j) := by
  have he := (kernelBound ⟨n,w,0⟩).2
  rw [← Nat.cast_sum, sum_bound, h, Bool.toNat_true] at he
  rw [he]
  apply prod_congr rfl
  intro j _
  exact topFactor_eq w.val j (by
    unfold slowRoot
    cases hr : w.val 0 <;> simp [hr] at h ⊢)

end Turns.Leading.TraceWord
