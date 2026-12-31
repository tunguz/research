import Turns.ReversalProjectionFluxNormBase
import Turns.ReversalProjectionFluxNormUnit
import Turns.ReversalProjectionFluxMarkState
import Turns.ReversalProjectionFluxOldBase

/-!
# Comparison of active and inactive normalization factors

The inactive factor is an exact Laurent unit. On active axes the two
geometric sums give an inverse through every weight below N when N ≤ t.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset PowerSeries Infinity.Jet Mark.Projection

variable (K : Type*) [Field K] (m N t : ℕ) (j : Fin 3)

private theorem act_sum (hj : j.val < m) :
    markEval K m ((datum K m t).normal N j) =
      ∑ k ∈ range N, ((X*C ((x K)⁻¹).val + X - X^2*C ((x K)⁻¹).val) *
        markEval K m (Mark.C ((datum K m t).u j)))^k := by
  refine mark_act_sum K m N t j (markEval K m) (mark_t_eq K m t) ?_ hj
  rw [markEval_param]
  rfl

theorem mark_u_at :
    At 0 (markEval K m (Mark.C ((datum K m t).u j))) := by
  rw [mark_u_sum K m t j (markEval K m) (markEval_C_V K m j)]
  exact At.sum fun k _ => ((mark_phase_at K j).mono (by decide : (0:ℤ) ≤ 1)).pow_zero k

private theorem rest_inv (hj : ¬j.val < m) :
    C (1+(x K).val-W K j) * markEval K m ((datum K m t).normal N j) = 1 := by
  have ha : ¬ (datum K m t).active j = true := fun h => hj (of_decide_eq_true h)
  have he := markEval_axis_one K m j
  rw [ite_eq_right hj] at he
  rw [Mark.Data.normal,ite_eq_right ha,← he,← map_mul,Mark.axis_cancel,map_one]

theorem mark_normal_rest (hj : ¬j.val < m) :
    (1+(Old.s K).r-(Old.i K m N j).W) * markEval K m ((datum K m t).normal N j) = 1 := by
  have he := rest_inv K m N t j hj
  rw [map_sub,map_add,map_one] at he
  simpa only [Old.s,Old.i,Transform.second,Transform.phase,ite_eq_right hj] using he

theorem mark_normal_at :
    At 0 (markEval K m ((datum K m t).normal N j)) := by
  by_cases hj : j.val < m
  · rw [act_sum K m N t j hj]
    have h := ((mark_radial_at K).mono (by decide : (0:ℤ) ≤ 1)).mul_le
      (mark_u_at K m t j) (by decide : (0:ℤ) ≤ 0+0)
    exact At.sum fun k _ => h.pow_zero k
  · exact inv_at_of_close (mark_axis_close K j) (rest_inv K m N t j hj)

theorem mark_u_normal_at :
    At 0 (markEval K m (Mark.C ((datum K m t).u j)) *
      markEval K m ((datum K m t).normal N j)) :=
  (mark_u_at K m t j).mul_le (mark_normal_at K m N t j) (by decide)

theorem mark_normal_act (hNt : N ≤ t) (hj : j.val < m) :
    Close N ((-(Old.s K).T+(Old.i K m N j).w-(Old.s K).ρ) *
      (markEval K m (Mark.C ((datum K m t).u j)) *
        markEval K m ((datum K m t).normal N j))) 1 := by
  have he : -(Old.s K).T+(Old.i K m N j).w-(Old.s K).ρ =
      1-C (U K j)-(X*C ((x K)⁻¹).val + X - X^2*C ((x K)⁻¹).val) := by
    simp only [Old.s,Old.i,Transform.second,Transform.phase,ite_eq_left hj]
    ring
  rw [he]
  exact mark_geom_close hNt (mark_phase_at K j) (mark_radial_at K)
    (mark_u_sum K m t j (markEval K m) (markEval_C_V K m j)) (act_sum K m N t j hj)

end Turns.Reversal.Straight.Flux
