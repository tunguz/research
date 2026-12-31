import Turns.ReversalMixedThird
import Turns.ReversalMixedAxisCutoff
import Turns.ReversalTriple

/-!
# Input boundary of the mixed-pole argument

The leading equations use an unprojected trace expansion. The remaining
inputs prescribe the common projection and finite truncations of the
three raw principal coefficients at the two isolated groups. Neither
the existence of an eliminated power series nor a branch selection
is among the assumptions.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : ℚ}

structure AnalyticInput (x : RepeatScaled c K) : Prop where
  leading : LeadingInput x
  cubic : CubicInput x
  principal : PrincipalInput x

variable [CompleteSpace K] {x : RepeatScaled c K}

theorem AnalyticInput.projected (h₃ : ‖(3:K)‖ < 1) (h : AnalyticInput x) :
    ProjectedData x := by
  refine ⟨h.leading.initial h₃,?_,h.principal⟩
  intro hb hc hp e t he hq ht
  obtain ⟨_,hd⟩ := h.cubic hb hc hp e t he hq ht
  exact hd.series h₃ hb hp ht

theorem AnalyticInput.exclude [IsAlgClosed K] (h₃ : ‖(3:K)‖ < 1)
    (hc : c ≠ 0) (h : AnalyticInput x) : residue x.B = 0 :=
  require_small x h₃ (x.pEq_ne hc) (h.projected h₃)

end Turns.ReversalMixed
