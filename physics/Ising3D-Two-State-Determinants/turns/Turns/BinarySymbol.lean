import Turns.BinaryStep
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul

/-! The twelve-state Laurent matrix for the binary witnesses. -/

namespace Turns.Binary

abbrev Site := Fin 3 → ℤ
abbrev Laurent := AddMonoidAlgebra (ZMod 2) Site

/-- Signed direction in the order `+x,-x,+y,-y,+z,-z`. -/
def direction (u : ℕ) : Site :=
  fun j => if j.val = u / 2 then (if u % 2 = 0 then 1 else -1) else 0

/-- States are encoded by `2 * u + a` for a ray `u` and internal index `a`. -/
noncomputable def symbol (block : ℕ → ℕ) : Matrix (Fin 12) (Fin 12) Laurent :=
  Matrix.of fun i j => AddMonoidAlgebra.single (direction (i.val / 2))
    (if Packed.edge block i.val j.val then 1 else 0)

end Turns.Binary
