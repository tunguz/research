import Turns.ReversalPolesStraight
import Turns.CycleBothIntegration
import Turns.ReversalPolesChartFinite

/-! # The three remaining normalized pole cases at three

For a uniform solution, the finite checks force either a straight residue
or one of the seven isolated points. After exclusion of isolated residues
and of a unit scale, backward propagation at two unit roots rules out a
nonzero determinant residue. Rescaling by a unit in the second stratum
preserves every pressure equation and sets the reversal half-trace to one.
-/

noncomputable section
namespace Turns.Reversal.Poles
open Walk

theorem three {q : ℚ} (hq : q ≠ 0) (hu : UniformOver q)
    (hc : Primary rootedRows) (ha : Finite.ArchiveRows rootedRows)
    (hr : RadicalChecks (subIdeal rootedRows rChart)) :
    ∃ (s : ℂ_[3]) (A B D : Mat ℂ_[3]) (p : Pt (integers ℂ_[3])),
      Normalized (-2/q) s A B D p ∧ ‖s‖ < 1 ∧
        (FirstCase p ∨ SecondCase p ∨ ThirdCase p) := by
  obtain ⟨s,A,B,D,p,h,hs,hS⟩ := straight_pole hq hu hc (Finite.chart_checks ha hr)
  have hQ : -2 / q ≠ 0 := div_ne_zero (by norm_num) hq
  have hd : residue (p 3) = 0 := by_contra (h.both_units_false hQ hs hS)
  exact h.cases hs hS hd

end Turns.Reversal.Poles
