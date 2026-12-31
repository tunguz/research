import Turns.ReversalMixedAxisThirdMask

/-! # Inclusion-exclusion for all three saturated axes -/
noncomputable section
namespace Turns.ReversalMixed.Third
open PowerSeries Reversal.ProjectionMoments
variable {R : Type*} [CommRing R]

def alternating (x : Mask → R) :=
  -x ⟨true,true,true⟩ + x ⟨false,true,true⟩ + x ⟨true,false,true⟩ + x ⟨true,true,false⟩
    - x ⟨true,false,false⟩ - x ⟨false,true,false⟩ - x ⟨false,false,true⟩ + x ⟨false,false,false⟩

theorem mask_active {F : Phases (Scale.Base R)} (hb : Bounded F 3) :
    Scale.cc R (active (omegaSeries R⟦X⟧) (xi R⟦X⟧) F 3) =
      alternating (fun m => m.project (Scale.cc R) 3 F) := by
  have hm (m : Mask) : m.project (Scale.cc R) 3 F =
      F.coeff.sum (fun e x => if m.pick 3 e then Scale.cc R x else 0) := rfl
  simp only [active,show 1 ≤ 3 by decide,show 2 ≤ 3 by decide, le_refl,ite_true,
    project,map_finsuppSum,alternating,hm,← Finsupp.sum_neg,← Finsupp.sum_add,
    ← Finsupp.sum_sub]
  apply Finsupp.sum_congr
  intro e he
  have h := hb e he
  unfold cost at h
  have hx (i : ℤ) : Scale.cc R (xi R⟦X⟧ i) = if i < 0 then -1 else 0 := by
    rw [xi_eq]; split <;> simp [Scale.cc_omega]
  by_cases ht : e.1+e.2.1+e.2.2+↑(3:ℕ) = (0:ℤ)
  · have ha : e.1 < 0 ↔ ¬ e.1 = 0 := by omega
    have hb : e.2.1 < 0 ↔ ¬ e.2.1 = 0 := by omega
    have hc : e.2.2 < 0 ↔ ¬ e.2.2 = 0 := by omega
    simp only [map_mul,hx,ha,hb,hc,Mask.pick,ht]
    by_cases h₁ : e.1 = 0 <;> by_cases h₂ : e.2.1 = 0 <;> by_cases h₃ : e.2.2 = 0 <;>
      simp [h₁,h₂,h₃]
  · simp only [map_mul,hx,Mask.pick,ht,false_and,ite_false]
    split_ifs <;> first | omega | simp

end Turns.ReversalMixed.Third
