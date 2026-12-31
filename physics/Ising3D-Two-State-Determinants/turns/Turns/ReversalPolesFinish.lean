import Turns.ReversalPolesAssembly
import Turns.ReversalRepeatFinAssemble
import Turns.ReversalMixedAnalytic
import Turns.ReversalStraightAssembly
import Turns.ReversalMomentClose

/-!
# Prime-three exclusions from the remaining local identities

The secondary-scale finite classifications and the double-axis term of the
third pole are now proved. The assumptions on the second pole concern
expansions at the normalized parameters. The assumptions on the third pole
concern a single-axis term, independently of any pressure match. This theorem
exhibits the obligations and does not assert them.
-/

noncomputable section
namespace Turns.Reversal.Poles

theorem exclusion {q : ℚ} (hq : q ≠ 0)
    (hc : Primary rootedRows) (ha : Finite.ArchiveRows rootedRows)
    (h22 : rootedRows 22 = Finite.polynomial Finite.F22)
    (hr : RadicalChecks (subIdeal rootedRows rChart))
    (hm : ∀ x : RepeatScaled (-2/q) ℂ_[3], ReversalMixed.AnalyticInput x)
    (hs : ∀ x : RepeatScaled (-2/q) ℂ_[3], residue x.B = 0 → Straight.ExpandedInput x)
    (hx : ReversalMoment.OneAxis ℂ_[3] CycleScale.norm_three) :
    ¬ UniformOver q := by
  have hQ : -2/q ≠ 0 := div_ne_zero (by norm_num) hq
  exact exclusion_of_inputs hq hc ha hr (repeated_finite_of ha h22 CycleScale.norm_three)
    ⟨fun x => (hm x).projected CycleScale.norm_three,
     fun x hb => (hs x hb).chart CycleScale.norm_three hQ hb⟩
    (ReversalMoment.oneAxis_extraction CycleScale.norm_three hx)

end Turns.Reversal.Poles
