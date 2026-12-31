import Turns.ReversalRepeatDegreeLineNest
import Turns.ReversalRepeatDegreeRow
import Turns.ReversalWalkTensorTrace
import Turns.ReversalRepeatNest

/-! # First variation of the actual integral rows for every positive bond order -/
noncomputable section
namespace Turns.Reversal.Poles.RepeatWalk
open Repeated RepeatDegree PowerSeries Axis

variable {K : Type*} [NormedField K] [CharZero K]

theorem firstVariation_of_projection (φ : Walk.Laurent (K⟦X⟧) →+* Three K)
    (hp : ∀ p, ct3 (φ p) = p.coeff 0)
    (hs : ∀ x, PowerSeries.map φ (ReversalTensor.scalar x) = C (PowerSeries.map embed x))
    (hw : ∀ j : Fin 3, PowerSeries.map φ ((ReversalTensor.weight (R:=K⟦X⟧) true +
      ReversalTensor.weight (R:=K⟦X⟧) false) j) = transpose _ (pz j)) :
    FirstVariation (W K) := by
  intro n hn
  have hn' : n ≠ 0 := by omega
  rw [defect_row K n hn', ReversalTensor.eval_T_of_log_series (R:=K⟦X⟧) _ _ hn',
    line_log_coeff φ hp hs hw, PowerSeries.algebraMap_apply, coeff_C_mul, bondLine_log]
  congr 1
  simp

theorem firstVariation (K : Type*) [NormedField K] [CharZero K] :
    FirstVariation (W K) :=
  firstVariation_of_projection (RepeatDegree.nest K) RepeatDegree.project_nest
    RepeatDegree.nest_scalar RepeatDegree.nest_weight

end Turns.Reversal.Poles.RepeatWalk
