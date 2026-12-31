import Turns.CyclicAlgebra
import Turns.Leading

/-!
# The nine parameters at the first pole of the reversal family

The two cross-label blocks may have diagonal entries. Their off-diagonal
entries are unsigned, so the parameter for a paired excursion is ξη.
-/

namespace Turns.ReversalFirst

structure Parameters (F : Type*) where
  α : F
  γ : F
  ξ : F
  η : F
  u₁ : F
  u₂ : F
  u₃ : F
  u₄ : F
  δ : F

variable {F : Type*}

def Parameters.κ [Mul F] (x : Parameters F) := x.ξ * x.η

open CyclicAlgebra in
def Parameters.block [CommRing F] (x : Parameters F) : Full F :=
  Matrix.fromBlocks (D x.α x.γ) (D x.u₁ x.ξ) (D x.u₂ x.η) (D x.u₃ x.u₄)

structure Parameters.Small [NormedField F] (x : Parameters F) : Prop where
  alpha : ‖x.α‖ < 1
  gamma : ‖x.γ‖ < 1
  xi : ‖x.ξ‖ < 1
  eta : ‖x.η‖ < 1
  u₁ : ‖x.u₁‖ < 1
  u₂ : ‖x.u₂‖ < 1
  u₃ : ‖x.u₃‖ < 1
  u₄ : ‖x.u₄‖ < 1
  delta : ‖x.δ‖ < 1

end Turns.ReversalFirst
