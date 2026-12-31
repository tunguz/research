import Turns.ReversalFirstExpansionSum
import Turns.PrecisionWordEval

/-! # Taylor expansion of the normalized uniform first-pole moment -/

namespace Turns.ReversalFirst
open CyclicAlgebra

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
  {A B C : Walk.Mat F} {x : Parameters F}

theorem rootedExpansion
    (hK : A - C = !![1,0;0,x.δ]) (hx : x.Small)
    (hs : ∀ i j, ‖B i j‖ < 1 ∧ ‖C i j‖ < 1)
    (ht : transform (U₀ (2 / (1 - x.δ))) (couple C B) = x.block) :
    RootedExpansion x A B C :=
  rooted_of_word hK hx (bounded_h₀ hx.delta) hs ht
    (Precision.wordCoeff_eq_full x.block hx.delta)

end Turns.ReversalFirst
