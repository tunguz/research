import Turns.ReversalPolesBridgeMark
import Turns.ReversalProjectionProjectChart

/-! # The state of the marked tensor in the projected chart -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries Infinity.Jet
open Mark.Projection (datum)

variable (K : Type*) [Field K] (m t : ℕ)

theorem mark_x_eq :
    markEval K m (Mark.C (datum K m t).x) = C (x K).val := by
  change markEval K m (Mark.C (ProjectionMoments.const (LaurentPolynomial.T 1))) = _
  rw [markEval_C_const,LaurentPolynomial.eval₂_T,zpow_one]

theorem mark_t_eq :
    markEval K m (Mark.C (datum K m t).t) = C ((x K)⁻¹).val := by
  change markEval K m (Mark.C (ProjectionMoments.const (LaurentPolynomial.T (-1)))) = _
  rw [markEval_C_const,LaurentPolynomial.eval₂_T,zpow_neg,zpow_one]

theorem mark_half_eq :
    markEval K m (Mark.C (datum K m t).half) = C (scal K (1/2)) := by
  change markEval K m (Mark.C (ProjectionMoments.const (LaurentPolynomial.C (1/2)))) = _
  rw [markEval_C_const,LaurentPolynomial.eval₂_C]

theorem mark_state_eq :
    (datum K m t).evalState (markEval K m) =
      Transform.second (x K) (param K 0) (param K 1) (param K 2) (param K 3) (param K 4)
        (scal K (1/2)) := by
  simp only [Mark.Data.evalState,Mark.Data.state,Transform.second,map_mul,map_sub,map_add,map_pow,
    map_ofNat,mark_x_eq,mark_t_eq,mark_half_eq,markEval_param]
  rfl

end Turns.Reversal.Straight.Flux
