import Turns.ReversalStraightFluxDegreeBasic

/-! # Combined degrees of the two geometric inverses and ground factors -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset MvPolynomial Tensor
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K] {m : ℕ}

set_option maxHeartbeats 1200000
namespace Tall

theorem param (j : Fin 16) (hj : j.val < 6) : Tall m 4 (X j : Ring K) := by
  apply var
  fin_cases j <;> first | contradiction | norm_num [charge,cost, Fin.sum_univ_three, vi, zi, wi,
    Finsupp.single_apply]

theorem invY : Tall m (-1) (X 6 : Ring K) := by
  apply var
  norm_num [charge,cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply]

theorem passive (j : Fin 3) (h : ¬ j.val < m) :
    Tall m 2 (X (wi j) : Ring K) := by
  apply var
  fin_cases j
  · change ¬ (0 : ℕ) < m at h
    norm_num [charge,cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply,h]
  · change ¬ (1 : ℕ) < m at h
    norm_num [charge,cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply,h]
  · change ¬ (2 : ℕ) < m at h
    norm_num [charge,cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply,h]
  all_goals split_ifs <;> omega

theorem active (j : Fin 3) (h : j.val < m) :
    Tall m 1 (X (vi j) : Ring K) := by
  apply var
  fin_cases j <;> norm_num [charge,cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply] at h ⊢ <;> split_ifs <;> omega

theorem inverse (j : Fin 3) :
    Tall m (-1) (X (zi j) : Ring K) := by
  apply var
  fin_cases j <;> norm_num [charge,cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply] <;> split_ifs <;> omega

end Tall

namespace Charge

theorem parameters (m : ℕ) : Param m (data K) := by
  have h (j : Fin 16) (hj : j.val < 6) := Tall.param (K:=K) (m:=m) j hj
  have hy := Tall.c (m:=m) (Y K)
  have h₂ := Tall.two (m:=m) (K:=K)
  exact ⟨h 5 (by decide),(h 5 (by decide)).mul Tall.invY,h 0 (by decide),h 1 (by decide),
    h 4 (by decide),h 3 (by decide),(h 2 (by decide)).sub (h₂.mul (h 4 (by decide))),
    Tall.invY,hy.mul (h 5 (by decide)),h₂.mul (hy.mul (h 0 (by decide))),
    hy.mul (h 1 (by decide)),hy.mul (h 2 (by decide))⟩

theorem site (m N : ℕ) (j : Fin 3) : Point m (axis K m N j) := by
  rw [axis]
  split
  next h =>
    have hr := Tall.c (m:=m) (Y K * LaurentPolynomial.T (-1))
    have hv := (Tall.active (K:=K) j h).mono (show (0:ℤ) ≤ 1 by decide)
    exact ⟨(Tall.one.add ((parameters m).a.mono (by decide))).sub hv, Tall.zero,
      Tall.inverse _,hr.neg.mul ((hr.neg.mul hv).geom _)⟩
  next h =>
    have hw := Tall.passive (K:=K) j h
    have hu : Tall m 0 (X (wi j) * X 6 : Ring K) := (hw.mul Tall.invY).mono (by decide)
    exact ⟨hu, hw, ((hu.sub ((parameters m).a.mono (by decide))).geom _).mono (by decide), Tall.zero⟩

end Charge

theorem Tall.ground (m : ℕ) : Tall m 1 (1-ground K m) := by
  have near (j : Fin 3) : Charge.Near m (factorAt K m j) := by
    rw [factorAt]
    split
    next h => exact (Charge.Near.one.minus Tall.y).plus ((Tall.c _).mul (Tall.active j h))
    next => exact Charge.Near.one
  exact ((near 0).times (near 1)).times (near 2)

end Turns.Reversal.Straight.Infinity.Jet

