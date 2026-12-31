import Turns.ReversalPolesThree
import Turns.ReversalPolesMidpoint
import Turns.ReversalFirst
import Turns.ReversalSharedRemaining
import Turns.ReversalMomentFinish
import Turns.ReversalRepeatTables
import Turns.ReversalMixedScaleEnd
import Turns.ReversalStraightBridge
import Turns.ReversalTriple

/-!
# Assembly of the prime-three exclusion, with explicit remaining inputs

Each of the three residue cases is derived from an actual putative solution.
The hypotheses name polynomial table identities and local expansion data.
In particular no pole exclusion, eigenvalue coincidence or strictness of a
derived scale is assumed. The table and series inputs below are obligations,
so this is a conditional result.
-/

noncomputable section
namespace Turns.Reversal.Poles
open Walk

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K]
variable {Q : ℚ} {s : K} {A B D : Mat K} {p : Pt (integers K)}

theorem RepeatScaled.excluded (x : RepeatScaled Q K)
    (h₃ : ‖(3 : K)‖ < 1) (hQ : Q ≠ 0)
    (hm : ReversalMixed.ProjectedData x)
    (ht : residue x.B = 0 → Straight.ChartInput x) : False := by
  have hne := x.pEq_ne hQ
  have hb := ReversalMixed.require_small x h₃ hne hm
  exact Straight.chart_exclusion x h₃ hb hne (ht hb)

theorem Normalized.first_excluded [CompleteSpace K]
    (h : Normalized Q s A B D p) (hs : ‖s‖ < 1) (hp : FirstCase p)
    (h₃ : ‖(3 : K)‖ < 1) (hQ : Q ≠ 0) : False := by
  obtain ⟨ha,hb,hr,hd,he,hg,hh,hi⟩ := h.first_bounds hp
  exact ReversalFirst.excluded h₃ Shared.shortTables hQ h.nonzero hs h.eq ha hb hr hd he hg hh hi


/-- The two expansion inputs after renormalizing the repeated pole. -/
structure RepeatIdentities (Q : ℚ) (K : Type*) [NormedField K]
    [CharZero K] [IsUltrametricDist K] : Prop where
  mixed : ∀ x : RepeatScaled Q K, ReversalMixed.ProjectedData x
  straight : ∀ x : RepeatScaled Q K, residue x.B = 0 → Straight.ChartInput x

theorem Normalized.second_excluded
    (h : Normalized Q s A B D p) (hs : ‖s‖ < 1) (hp : SecondCase p)
    (h₃ : ‖(3 : K)‖ < 1) (hQ : Q ≠ 0) (hf : RepeatFinite K) (he : RepeatIdentities Q K) :
    False := by
  obtain ⟨t,U,V,W,hI⟩ := h.repeatInput hs hp h₃
  obtain ⟨x⟩ := hI.second_scale h₃ hQ hf
  exact x.excluded h₃ hQ (he.mixed x) (he.straight x)

theorem exclusion_of_inputs {q : ℚ} (hq : q ≠ 0)
    (hc : Primary rootedRows) (ha : Finite.ArchiveRows rootedRows)
    (hr : RadicalChecks (subIdeal rootedRows rChart))
    (hi : RepeatFinite ℂ_[3])
    (he : RepeatIdentities (-2/q) ℂ_[3]) (hx : ReversalMoment.Extraction ℂ_[3]) :
    ¬ UniformOver q := by
  intro hu
  have hQ : -2/q ≠ 0 := div_ne_zero (by norm_num) hq
  obtain ⟨s,A,B,D,p,h,hs,h₁|h₂|h₃⟩ := three hq hu hc ha hr
  · exact h.first_excluded hs h₁ CycleScale.norm_three hQ
  · exact h.second_excluded hs h₂ CycleScale.norm_three hQ hi he
  · exact ReversalMoment.third hQ h hs h₃ CycleScale.norm_three hx

end Turns.Reversal.Poles
