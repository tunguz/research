import Turns.ReversalProjectionFluxRatio
import Turns.ReversalProjectionFluxDen
import Turns.ReversalProjectionFluxMark
import Turns.ReversalProjectionFluxNorm
import Turns.ReversalProjectionFluxProduct

/-! # Comparison of normalized finite marked determinants -/
noncomputable section
namespace Turns.Reversal.Straight.Flux.Ratio
open Mark.Projection

variable (K : Type*) [Field K] (m N t : ℕ)

def markedDet := markEval K m ((datum K m t).determinant N)

def unitRow (j : Fin 3) :=
  unit (Old.s K) (Old.i K m N j)
    (markEval K m (Mark.C ((datum K m t).u j)))
    (markEval K m ((datum K m t).normal N j))

theorem unit_close (j : Fin 3) (ht : N ≤ t) :
    Close N (unitRow K m N t j) 1 := by
  rw [unitRow,unit]
  split
  · rename_i hj
    exact mark_normal_act K m N t j ht ((Old.active K m N j).mp hj)
  · rename_i hj
    rw [mark_normal_rest K m N t j (mt (Old.active K m N j).mpr hj)]
    exact Close.refl _ _

theorem all_units (ht : N ≤ t) :
    Close N (three (unitRow K m N t)) 1 :=
  three_one (by omega) (unit_close K m N t 0 ht)
    (unit_close K m N t 1 ht) (unit_close K m N t 2 ht)

theorem mark_ratio :
    markedDet K m N t * (oldDen K m N 0 * oldDen K m N 1 * oldDen K m N 2) =
      Tensor.value (Old.s K) (Old.i K m N 0) (Old.i K m N 1) (Old.i K m N 2) *
        three (unitRow K m N t) := by
  rw [markedDet,mark_determinant_eq]
  exact ratio (Old.s K) (Old.i K m N) (fun j => markEval K m (Mark.C ((datum K m t).u j)))
    (fun j => markEval K m ((datum K m t).normal N j))

end Turns.Reversal.Straight.Flux.Ratio
