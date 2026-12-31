import Turns.ReversalMomentAxisDualReadRows
import Turns.ReversalMomentExactTraceLift

/-! # Realizing the upper single-axis coefficient over the valuation ring -/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries Reversal.Poles

/-- At this order the inactive square root is needed only through its first jet.
Choose that jet over the valuation ring before passing to either field. -/
theorem dual_upper {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (h₃ : ‖(3:K)‖ < 1) (P E B G : integers K) :
    ∃ v : (integers K)⟦X⟧, ∃ U : ℕ → ℕ → integers K,
      ∃ H : ℕ → (Inactive (ClosedResidue K) →+ ClosedResidue K),
      constantCoeff v = 1 ∧ 2*coeff 1 v = -1 ∧
      (∀ u n, u ≤ 2 → residue (U u n) =
        H u ((rootA (residue P) (residue E) (PowerSeries.map residue v))^n)) ∧
      ∀ k : ℕ, 2 ≤ k → ¬ 3 ∣ k →
        let t := PowerSeries.map (integers K).subtype v;
        -singleRead K k
          (coeff (k+2) (dualLog (rootA (P:K) E t) (thirdB (P:K) E B) (thirdC (P:K) E G B t))) =
          upperCT (P:K) E t (fun u n => (U u n : K)) k := by
  obtain ⟨h,hh⟩ := half_unit h₃
  let v : (integers K)⟦X⟧ := 1 - C h * X
  refine ⟨v, cubicRow P E G B v, cubicRead (residue P) (residue E) (residue G)
    (residue B) (PowerSeries.map residue v), ?_, ?_, ?_, ?_⟩
  · simp [v]
  · simp [v,coeff_one,hh]
  · intro u n _
    exact map_cubicRow residue P E G B v u n
  · intro k _ _
    dsimp only
    rw [dual_read]
    have hrow : (fun u n => ((cubicRow P E G B v u n : integers K) : K)) =
        cubicRow (P:K) E G B (PowerSeries.map (integers K).subtype v) :=
      funext fun u => funext fun n => map_cubicRow (integers K).subtype P E G B v u n
    rw [hrow]

end Turns.ReversalMoment.Cone
