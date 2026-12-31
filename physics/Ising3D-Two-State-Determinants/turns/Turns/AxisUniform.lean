import Turns.AxisUMinus18Proof
import Turns.AxisUMinus16Proof
import Turns.AxisUPlus18Proof
import Turns.AxisExclusion
import Turns.PressureCube

/-! Complete uniform-sign axis obstructions, with pressure computed by box transfer. -/
namespace Turns.Axis

theorem uniform_exact {s : ℚ} (hs : s = 1 ∨ s = -1) : Excluded .uniform s 18 := by
  apply uniform_18 hs _ Pressure.coeff_eighteen
  rcases hs with rfl | rfl
  · exact UPlus18.checked
  · exact UMinus18.checked

theorem uniform_negative_exact : Excluded .uniform (-1) 16 :=
  uniform_minus_16 UMinus16.checked

end Turns.Axis
