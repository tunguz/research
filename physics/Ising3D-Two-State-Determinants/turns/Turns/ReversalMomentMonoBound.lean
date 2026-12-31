import Turns.ReversalMomentMonoInactive
import Turns.ReversalMomentAnalytic

/-! # Bounds and zero coefficients of inactive factors -/
noncomputable section
namespace Turns.ReversalMoment.Mono
open PowerSeries IsUltrametricDist Analytic
open AddMonoidAlgebra (single)

theorem d₂_entry (K : Type*) [CommRing K] : (d₂ K).coeff 0 = 2 := by
  simpa [show Nat.centralBinom 1 = 2 by decide] using (ct_planes K 1 0)

theorem d₃_entry (K : Type*) [CommRing K] : (d₃ K).coeff 0 = 2 := by
  simpa [show Nat.centralBinom 1 = 2 by decide] using (ct_planes K 0 1)

variable {K : Type} [NormedField K] [IsUltrametricDist K]

private theorem three_bound (i j : ℤ × ℤ) :
    Bounded (C (2 - single i (1:K) - single j 1)) 1 := by
  have unit (t : ℤ × ℤ) (r : K) (hr : ‖r‖ ≤ 1) (s : ℤ × ℤ) :
      ‖(single t r).coeff s‖ ≤ 1 := by
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    split
    · exact hr
    · simp
  have h₂ : ‖(2:K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have h : (2 : Inact K) = single 0 (2:K) := by
    change (2 : Inact K) = AddMonoidAlgebra.singleZeroRingHom (2:K)
    rw [map_ofNat]
  intro n s
  rw [coeff_C]
  split
  · simp only [h,sub_eq_add_neg,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_add_le_max _ _).trans (max_le (unit 0 2 h₂ s) ?_)
      rw [norm_neg]
      exact unit i 1 (norm_one.le) s
    · rw [norm_neg]
      exact unit j 1 (norm_one.le) s
  · simp

theorem d₂_bound (K : Type) [NormedField K] [IsUltrametricDist K] :
    Bounded (C (d₂ K)) 1 := three_bound _ _

theorem d₃_bound (K : Type) [NormedField K] [IsUltrametricDist K] :
    Bounded (C (d₃ K)) 1 := three_bound _ _

end Turns.ReversalMoment.Mono
