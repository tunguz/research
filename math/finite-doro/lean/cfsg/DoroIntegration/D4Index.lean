import DoroPilot.D4StandardTables
import CFSG.LieType.Chevalley.OrdinaryEOuterOrder

/-! Index the signed simple roots of the hyperbolic model in Cartan order.
The middle vertex is 2, and the graph involution interchanges 0 and 1. -/

namespace Doro.Imported

open Doro.D4 CFSG.Blueprint.Chevalley

def pinIndex : Node ≃ Fin 4 where
  toFun n := match n with
    | .central => 2
    | .a => 3
    | .b => 0
    | .c => 1
  invFun i := ![.b,.c,.central,.a] i
  left_inv n := by cases n <;> rfl
  right_inv i := by change Fin 4 at i; fin_cases i <;> rfl

end Doro.Imported
