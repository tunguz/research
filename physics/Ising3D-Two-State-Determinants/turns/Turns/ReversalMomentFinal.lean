import Turns.ReversalMomentClose
import Turns.ReversalMomentAxisJetSum
import Turns.ReversalMomentOrdered

/-! # Exclusion of the third pole

The lower-weight row uses the analytic root over the two inactive
axes and the convergent marker sum. The upper row uses a finite jet
in the displacement from the leading axis. The resulting estimates
are simultaneous for every multiplicative scale and moment order.
-/
noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles Walk

theorem oneAxis (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K]
    [CompleteSpace K] (h₃ : ‖(3:K)‖ < 1) : OneAxis K h₃ := by
  intro x j q p e g b hx hj hq S
  obtain ⟨a,hA⟩ := lower_realized h₃ hx hj hq S
  obtain ⟨v,U,H,hv,hU,hB⟩ := upper_realized h₃ S.P S.E S.B (S.half h₃)
  exact ⟨⟨a,v,hv,U,H,hU,fun k _ => hA k,hB⟩⟩

theorem third_complete {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [CompleteSpace K] [IsAlgClosed K] {Q : ℚ} (hq : Q ≠ 0)
    {s : K} {A B D : Mat K} {Y : Pt (integers K)} (h : Normalized Q s A B D Y)
    (hs : ‖s‖ < 1) (hS : ThirdCase Y) (h₃ : ‖(3:K)‖ < 1) : False :=
  third_of_oneAxis hq h hs hS h₃ (oneAxis K h₃)

end Turns.ReversalMoment
