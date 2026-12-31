import Turns.ReversalPolesRadVerify
import Turns.ReversalPolesRadRect
import Turns.ReversalPolesRadEval13

/-! The packed multipliers for generator 1, reduction 3, are actual polynomials. -/
namespace Turns.Reversal.Poles.Rad.Grid

set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem witness13 : Realized co13 := by
  have h : co13.all (Fast.support box 30 24) = true := by decide +kernel
  exact fun s hs => Fast.witness (List.all_eq_true.mp h s hs)

end Turns.Reversal.Poles.Rad.Grid
