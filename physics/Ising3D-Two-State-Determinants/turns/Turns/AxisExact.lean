import Turns.AxisUniform
import Turns.AxisMixed
import Turns.AxisMMinus18Proof
import Turns.AxisMPlus18Proof

/-!
# Degree eighteen suffices for every canonical sign choice

The mixed certificates use weight 32 instead of the weight 30 of the
earlier degree-22 calculation. Both proofs use the pressure coefficients
derived in Lean from free boxes.
-/
namespace Turns.Axis

theorem mixed_exact {s : ℚ} (hs : s = 1 ∨ s = -1) : Excluded .mixed s 18 := by
  apply mixed_of_exact hs
  rcases hs with rfl | rfl
  · exact MPlus18.checked
  · exact MMinus18.checked

theorem exact18 (b : Pattern) (s : ℚ) (hs : s = 1 ∨ s = -1) : Excluded b s 18 := by
  cases b
  · exact uniform_exact hs
  · exact mixed_exact hs

end Turns.Axis
