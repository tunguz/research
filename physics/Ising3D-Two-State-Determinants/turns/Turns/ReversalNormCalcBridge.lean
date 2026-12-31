import Turns.ReversalNormCalcPoly
import Turns.ReversalNormLift
import Turns.LaurentNorm

/-!
# The integer ghosts of the actual Laurent lifts

The polynomial recurrence is the coefficient equation for the logarithmic
derivative. This proof of the recurrence has no order cutoff. Only its
final evaluation uses the maximum order 72.
-/

noncomputable section
namespace Turns.ReversalNorm
open Finset

theorem expand_C (a : ℕ) : expand (MvPolynomial.C a) = (a : Phase) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem expand_ax (i : Fin 3) :
    expand (MvPolynomial.X ⟨2*i.val, by omega⟩ + MvPolynomial.X ⟨2*i.val+1, by omega⟩) = ax i := by
  rw [map_add, expand, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', ax]
  have hu : rays ⟨2*i.val, by omega⟩ = Walk.step (i,true) := by
    funext k
    fin_cases i <;> fin_cases k <;> rfl
  have hv : rays ⟨2*i.val+1, by omega⟩ = Walk.step (i,false) := by
    funext k
    fin_cases i <;> fin_cases k <;> rfl
  rw [hu,hv]

theorem expand_pair : expand (MvPolynomial.X 0 * MvPolynomial.X 1) = 1 := by
  rw [map_mul, expand, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
    AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
  have h : rays 0 + rays 1 = 0 := by funext i; fin_cases i <;> rfl
  rw [h]

theorem expand_Q (j : Fin 7) (n : ℕ) :
    expand (Q j n) = liftCoeff j n := by
  rw [Q, liftCoeff, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,b,c,v⟩ _
  have h₀ : expand (MvPolynomial.X 0 + MvPolynomial.X 1) = ax 0 := expand_ax 0
  have h₁ : expand (MvPolynomial.X 2 + MvPolynomial.X 3) = ax 1 := expand_ax 1
  have h₂ : expand (MvPolynomial.X 4 + MvPolynomial.X 5) = ax 2 := expand_ax 2
  simp only [Function.comp_apply, letter]
  rw [map_mul, map_pow, expand_pair, one_pow, mul_one]
  simp only [map_mul, map_pow, h₀, h₁, h₂, expand_C]

theorem ghost_rec (j : Fin 7) (n : ℕ) :
    ghosts j (n+1) = MvPolynomial.C (n+1) * Q j (n+1) +
      ∑ i ∈ range (n+1), Q j (i+1) * ghosts j (n-i) := by
  unfold ghosts
  rw [window]
  simp only [↓reduceIte, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    window_delay]
  congr 1
  rcases le_total 12 (n+1) with h|h
  · exact sum_subset (range_mono h) fun i _ hi => by
      simp only [mem_range] at hi
      rw [Q_zero j _ (by omega), zero_mul]
  · symm
    exact sum_subset (range_mono h) fun i _ hi => by
      simp only [mem_range] at hi
      rw [show n-i=0 by omega]
      simp [ghosts,window]

def expanded (j : Fin 7) (n : ℕ) := expand (ghosts j n)

theorem expanded_rec (j : Fin 7) (n : ℕ) :
    expanded j (n+1) = ↑(n+1 : ℕ) * liftCoeff j (n+1) +
      ∑ i ∈ range (n+1), liftCoeff j (i+1) * expanded j (n-i) := by
  simp only [expanded, ghost_rec, Nat.cast_add, map_add, map_sum, map_mul, expand_C, expand_Q]

open PowerSeries

theorem logarithmic_eq (j : Fin 7) :
    X * LaurentNorm.logarithmic (liftDet j) = -PowerSeries.mk (expanded j) := by
  have hu : IsUnit (liftDet j) := by
    rw [isUnit_iff_constantCoeff, liftDet_one]; exact isUnit_one
  apply hu.mul_right_cancel
  rw [mul_assoc, ← LaurentNorm.dlog (liftDet_one j), mul_comm (-_), liftDet, mul_neg,
    sub_mul, one_mul]
  ext n : 1
  rw [Ising3D.coeff_X_mul_derivative, map_sub, coeff_one, coeff_mk, map_neg, map_sub,
    coeff_mk, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => coeff i (PowerSeries.mk (liftCoeff j)) * coeff k (PowerSeries.mk (expanded j)))]
  cases n with
  | zero => simp [expanded, ghosts, window, liftCoeff_zero]
  | succ n =>
    rw [sum_range_succ']
    simp only [coeff_mk, liftCoeff_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub,
      Nat.succ_ne_zero, ↓reduceIte, zero_sub]
    rw [expanded_rec]
    ring

/-- The ghost convention of LaurentNorm uses index k for degree k+1. -/
theorem ghost_liftDet (j : Fin 7) (k : ℕ) (hk : k < 72) :
    LaurentNorm.ghost (liftDet j) k = ghostTable j (k+1) := by
  rw [LaurentNorm.ghost, ← coeff_succ_X_mul, logarithmic_eq, map_neg, coeff_mk,
    ghostTable_eq j _ (by omega), AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  rfl

end Turns.ReversalNorm
