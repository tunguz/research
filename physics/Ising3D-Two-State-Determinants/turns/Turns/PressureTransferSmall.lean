import Turns.PressurePackedLog
import Mathlib.Data.Nat.Choose.Bounds

/-! # Packed evaluation with a uniform binomial bound -/

namespace Turns.Pressure

/-- For the smaller cross-sections the bound by all subsets is sufficient.
Use `2*b` bits per coefficient, one half for each edge degree. -/
def smallLog (n L W Z : ℕ) : ℤ :=
  let b := Ising3D.boxNb L W Z / 2 + 1
  boxLogScaled n (fun j ↦ (Packed.evaluate (b*(2*n+2)) b L W Z / 2^(b*(2*j))) % 2^(2*b))

theorem smallLog_eq (n L W Z : ℕ) : smallLog n L W Z = boxLogScaled n (isoCount L W Z) := by
  symm
  apply boxLogScaled_packed L W Z n (Ising3D.boxNb L W Z / 2 + 1)
  intro k _
  exact lt_of_le_of_lt (Nat.choose_le_two_pow _ k) (Nat.pow_lt_pow_right one_lt_two (by omega))

end Turns.Pressure
