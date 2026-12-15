import EvansDisplacementData
import EvansCodazziDerivative

/-! Residual displacement derivatives intertwine with the physical ODE
on the full exterior, without conditions on any particular solution. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384
noncomputable section
namespace PC3461.Evans.Symbol

def displacementDefect (i : Fin 20) (j : Fin 5) : Scalar :=
  fracDot (disp i j) -
    (Scalar.sum (fun k => (evolution i k).expr * (disp k j).expr) -
      Scalar.sum (fun k => (disp i k).expr * (shiftLaw k j).expr))

theorem displacement_test : ∀ i j,
    (displacementDefect i j).test ⟨2^512,52,5⟩ = true := by decide +kernel

#print axioms displacement_test
end PC3461.Evans.Symbol
