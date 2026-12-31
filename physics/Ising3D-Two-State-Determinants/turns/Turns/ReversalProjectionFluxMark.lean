import Turns.ReversalProjectionFluxMarkBase
import Turns.ReversalProjectionFluxMarkState

/-!
# Exact realization of the marked determinant

The active inverse in the projected site is replaced by the marked
polynomial. Both the inactive geometric sum and all three normalizing
factors retain their finite truncation orders.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries Infinity.Jet
open Mark.Projection (datum)

variable (K : Type*) [Field K] (m N t : ℕ)

theorem mark_v_eq (j : Fin 3) :
    markEval K m (Mark.C ((datum K m t).v j)) = 1 - C (U K j) := by
  change markEval K m (Mark.C (1 - ProjectionMoments.V j)) = _
  rw [markEval_C,map_sub,map_one,markPhase_V,map_sub,map_one]

theorem mark_z_eq (j : Fin 3) :
    markEval K m (Mark.C ((datum K m t).z j)) = C (Ui K j) :=
  markEval_C_W K m j

theorem mark_W_eq (j : Fin 3) (hj : ¬j.val < m) :
    markEval K m ((datum K m t).W j) = C (W K j) := by
  rw [Mark.Data.W,map_sub,map_add,map_one,mark_x_eq,markEval_axis_one,ite_eq_right hj,
    map_sub,map_add,map_one,sub_sub_cancel]

theorem mark_site_eq (j : Fin 3) :
    MarkTensor.clean ((datum K m t).evalSite N (markEval K m) j) =
      { Transform.phase (x K) (W K) (U K) (Ui K) m N j with
        u := markEval K m (Mark.C ((datum K m t).u j)) } := by
  have ha : markEval K m (datum K m t).state.a = X^2*C ((x K)⁻¹).val := by
    change ((datum K m t).evalState (markEval K m)).a = _
    rw [mark_state_eq]
    rfl
  have ht : markEval K m (datum K m t).state.T = X*C ((x K)⁻¹).val := by
    change ((datum K m t).evalState (markEval K m)).T = _
    rw [mark_state_eq]
    rfl
  by_cases hj : j.val < m
  · have hact : (datum K m t).active j = true := decide_eq_true hj
    simp only [MarkTensor.clean,Mark.Data.evalSite,Mark.Data.site,hact,Transform.phase,
      ite_eq_left hj,↓reduceIte,map_add,mark_v_eq,mark_z_eq,ha,sub_add_eq_add_sub]
  · have hact : (datum K m t).active j = false := decide_eq_false hj
    simp only [MarkTensor.clean,Mark.Data.evalSite,Mark.Data.site,hact,Transform.phase,
      ite_eq_right hj,Bool.false_eq_true,↓reduceIte,Mark.geo,geom,Mark.Data.restStep,
      map_sum,map_pow,map_mul,map_sub,ha,ht,mark_W_eq K m t j hj,
      mul_comm (X*C ((x K)⁻¹).val) (C (W K j))]

theorem mark_determinant_eq :
    let d := datum K m t
    let s := Transform.second (x K) (param K 0) (param K 1) (param K 2) (param K 3)
      (param K 4) (scal K (1/2))
    let b := fun j => { Transform.phase (x K) (W K) (U K) (Ui K) m N j with
      u := markEval K m (Mark.C (d.u j)) }
    let a := fun j => markEval K m (d.normal N j)
    markEval K m (d.determinant N) =
      Tensor.tri (Tensor.H s (b 0)*a 0) (Tensor.H s (b 1)*a 1) (Tensor.H s (b 2)*a 2)
        (Tensor.U s (b 0)*a 0) (Tensor.U s (b 1)*a 1) (Tensor.U s (b 2)*a 2)
        (Tensor.cross s (b 0) (b 1)*a 0*a 1) (Tensor.cross s (b 1) (b 2)*a 1*a 2)
        (Tensor.cross s (b 2) (b 0)*a 2*a 0) := by
  have hinv : markEval K m (Mark.C (datum K m t).x) *
      markEval K m (Mark.C (datum K m t).t) = 1 := by
    rw [mark_x_eq,mark_t_eq,← map_mul,Units.mul_inv,map_one]
  have hτ : markEval K m Mark.tau = 1-markEval K m (Mark.C (datum K m t).x) := by
    rw [markEval_tau,mark_x_eq,map_sub,map_one]
  simpa only [mark_state_eq,mark_site_eq] using
    MarkTensor.determinant_eq (datum K m t) N (markEval K m) hinv hτ

end Turns.Reversal.Straight.Flux
