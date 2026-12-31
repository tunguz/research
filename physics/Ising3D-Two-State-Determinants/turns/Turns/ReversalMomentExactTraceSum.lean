import Turns.AxisLog
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Removing a marker after a fixed inner truncation

Vanishing in the outer variable gives the formal logarithm. Divisibility
by the inner variable makes its degree-k row a polynomial in the marker.
Evaluating this finite row at one then commutes with the logarithm.
-/

noncomputable section
namespace Turns.ReversalMoment
open PowerSeries Finset

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private def cut (P : Polynomial A⟦X⟧) (k : ℕ) :=
  ∑ j ∈ range (k+1), Polynomial.C (algebraMap ℚ A⟦X⟧ (-1 / (j:ℚ))) * P^j

private theorem cut_eval (P : Polynomial A⟦X⟧) (hX : Polynomial.C X ∣ P) (k : ℕ) :
    coeff k ((cut P k).eval 1) = coeff k (logOf (1 - P.eval 1)) := by
  have hc : constantCoeff (P.eval 1) = 0 := by
    obtain ⟨Q,rfl⟩ := hX
    rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, constantCoeff_X, zero_mul]
  rw [Axis.coeff_log_complement _ hc, cut, Polynomial.eval_finsetSum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, algebraMap_apply,
    coeff_C_mul]

private theorem cut_row (P : Polynomial A⟦X⟧) (hP : P.coeff 0 = 0)
    (hX : Polynomial.C X ∣ P) (k m : ℕ) :
    coeff k (coeff m (logOf (1-(↑P : A⟦X⟧⟦X⟧)))) = coeff k ((cut P k).coeff m) := by
  have hc : constantCoeff (↑P : A⟦X⟧⟦X⟧) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hP]
  let f (j : ℕ) := coeff k (algebraMap ℚ A⟦X⟧ (-1 / (j:ℚ)) *
    coeff m ((↑P : A⟦X⟧⟦X⟧)^j))
  have hu (j : ℕ) (hj : m < j) : f j = 0 := by
    obtain ⟨F,hF⟩ := X_dvd_iff.mpr hc
    dsimp only [f]
    rw [hF, mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero, map_zero]
  have hv (j : ℕ) (hj : k < j) : f j = 0 := by
    obtain ⟨Q,hQ⟩ := hX
    dsimp only [f]
    rw [hQ, Polynomial.coe_mul, Polynomial.coe_C, mul_pow, ← map_pow,
      coeff_C_mul, mul_left_comm, coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [Axis.coeff_log_complement _ hc, map_sum, cut, Polynomial.finsetSum_coeff, map_sum]
  simp only [← Polynomial.coeff_coe, Polynomial.coe_mul, Polynomial.coe_C, coeff_C_mul, Polynomial.coe_pow]
  change (∑ j ∈ range (m+1), f j) = ∑ j ∈ range (k+1), f j
  rcases le_total m k with h|h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ h'
    exact hu j (by simp at h'; omega)
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ h'
    exact hv j (by simp at h'; omega)

theorem marker_sum (P : Polynomial A⟦X⟧) (hP : P.coeff 0 = 0)
    (hX : Polynomial.C X ∣ P) (k : ℕ) :
    (∃ N : ℕ, ∀ m ≥ N, coeff k (coeff m (logOf (1-(↑P : A⟦X⟧⟦X⟧)))) = 0) ∧
    (∑ᶠ m, coeff k (coeff m (logOf (1-(↑P : A⟦X⟧⟦X⟧))))) = coeff k (logOf (1-P.eval 1)) := by
  have ht (m : ℕ) (hm : (cut P k).natDegree + 1 ≤ m) :
      coeff k (coeff m (logOf (1-(↑P : A⟦X⟧⟦X⟧)))) = 0 := by
    rw [cut_row P hP hX, Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]
  refine ⟨⟨_, ht⟩, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s:=range ((cut P k).natDegree+1)),
    ← cut_eval P hX, Polynomial.eval_eq_sum_range, map_sum]
  · apply sum_congr rfl
    intro m _
    rw [one_pow, mul_one, cut_row P hP hX]
  · intro m hm
    simp only [mem_coe, mem_range]
    exact lt_of_not_ge (fun h => hm (ht m h))

end Turns.ReversalMoment
