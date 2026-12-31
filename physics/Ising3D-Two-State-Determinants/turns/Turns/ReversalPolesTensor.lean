import Turns.ReversalPolesWeighted
import Turns.ReversalRepeatNest
import Turns.ReversalWalkTensorTrace

/-! # The repeated-pole constant-term law for every degree and weight -/
noncomputable section
namespace Turns.Reversal.Poles.RepeatWalk
open PowerSeries Repeated RepeatDegree

variable {K : Type*} [NormedField K] [CharZero K]

private theorem map_factor (n : ℕ) :
    algebraMap ℚ K⟦X⟧ (-(n:ℚ)/3) = C (-(n:K)/3) := by
  have he : algebraMap ℚ K⟦X⟧ = C.comp (algebraMap ℚ K) := RingHom.ext_rat _ _
  rw [he,RingHom.comp_apply,map_div₀,map_ofNat,map_neg,map_natCast]

set_option maxHeartbeats 600000 in
theorem tensorWalk : TensorWalk (W K) := by
  intro n m x
  by_cases hn : n = 0
  · simp [hn,W,integral]
  rw [eval_weighted,specialize_W _ _ hn,ReversalTensor.eval_T_of_log_series _ _ hn]
  rw [map_factor,coeff_C_mul,← project_nest,← coeff_map (nest K)]
  let p := input (C (2:K)⁻¹) 0 (fun i => C (x i) * X ^ Repeated.weight i)
  have he : PowerSeries.map (nest K) (logOf (ReversalTensor.series p)) =
      logOf (PowerSeries.map (nest K) (ReversalTensor.series p)) :=
    RepeatWalk.map_log (R:=Walk.Laurent (PowerSeries K)) (S:=Three K) (nest K) (ReversalTensor.series p) (ReversalTensor.constant_series p)
  erw [he,nest_bond]
  have hh : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0)
  rw [← bond_log _ _ _ _ _ _ _ hh m (2*n),projectSeries,coeff_mk]

end Turns.Reversal.Poles.RepeatWalk
