import Turns.ReversalSharedEnd
import Turns.ReversalSharedUnit
import Turns.ReversalSharedUb18

/-!
# Excluding a shared eigenvalue in either orientation

Eight rooted polynomial identities suffice. A possible pole in the
pressure scale is handled by the eighteenth row. On the remaining charts,
the proof uses ultrametric jets in the first chart and a finite tropical
infeasibility certificate in the second chart.
-/
noncomputable section
namespace Turns.Reversal.Shared
open Matrix Walk Poles IsUltrametricDist

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K]
    {Q : ℚ} {s δ : K} {A B C : Mat K}

theorem excluded
    (h₃ : ‖(3:K)‖ < 1) (tables : Tables K)
    (hQ : Q ≠ 0) (hs : s ≠ 0) (h : Poles.Rows Q s A B C)
    (hK : A - C = !![1,0;0,δ])
    (hx : ‖δ+C.trace‖ < 1) (hr : ‖C.trace/2‖ < 1)
    (hb : ‖B.trace‖ < 1) (hi : ‖(B*C).trace‖ < 1)
    (hL : ∃ l : K, (![1,l] ᵥ* (A+C) = ![1,l] ∧ ![1,l] ᵥ* B = 0) ∨
         (![1,l] ᵥ* (Aᵀ+Cᵀ) = ![1,l] ∧ ![1,l] ᵥ* Bᵀ = 0)) : False := by
  obtain ⟨θ,D,E,r,i,y,ht,ht1,hr',hi',hy,hfit,hde⟩ :=
    to_chart_normalized h₃ tables hQ hs h hK hx hr hb hi hL
  rcases hde with ⟨rfl,he⟩ | ⟨rfl,hd⟩
  · exact Ux.raw_excluded_with_unit h₃ E θ r i y he ht ht1 hr' hi'
      (Ux.of_P (Ux.of_tables tables) hQ hy ht hfit) (Ux.unit_conflict h₃)
  · have hj : ‖i - 2*θ*r‖ < 1 := by
      apply Ux.sub_lt hi'
      rw [norm_mul, Ux.two_norm h₃]
      exact (mul_le_of_le_one_right (norm_nonneg _) hr'.le).trans_lt ht1
    have hw := tables.ub θ D r i (norm_pos_iff.mp ht)
    have hf : Ub.row D θ r (i - 2*θ*r) 0 ≠ 0 := by
      rw [← hw 0 (by decide), hfit.four]
      exact mul_ne_zero (Rat.cast_ne_zero.mpr hQ) (pow_ne_zero _ (norm_pos_iff.mp hy))
    refine Ub.no_chart18 h₃ hd ht1 hr' hj (norm_pos_iff.mp hy) hf ?_
    intro k hk
    rw [← hw k hk, ← hw 0 (by decide), hfit.coeff k]

end Turns.Reversal.Shared
