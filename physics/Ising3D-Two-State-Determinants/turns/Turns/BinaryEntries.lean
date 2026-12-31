import Turns.BinarySymbol

/-! Laurent coefficient entries for the two binary Jacobians. -/

noncomputable section
namespace Turns.Binary

/-- The row and column indices within a turn block are `j / 2 % 2` and `j % 2`.
Remove that edge and extract displacement opposite to its source direction. -/
def entry (block : ℕ → ℕ) (i : ℕ) (j : Fin 96) : ZMod 2 :=
  let u := j.val / 16
  let v := Packed.dest (j.val / 4)
  let a := j.val / 2 % 2
  let b := j.val % 2
  let r : Fin 12 := ⟨2 * v + b, by unfold v Packed.dest b; split <;> omega⟩
  let s : Fin 12 := ⟨2 * u + a, by unfold u a; omega⟩
  ((symbol block ^ (2 * i + 3)) r s).coeff (-direction u)

def evenColumn (j : Fin 48) : Fin 96 := ⟨2 * j.val, by omega⟩

def D74 (i : Fin 36) (j : Fin 48) : ZMod 2 :=
  entry Packed.block74 i.val (evenColumn j)

def D148 (i : Fin 73) (j : Fin 96) : ZMod 2 :=
  entry Packed.block148 i.val j

end Turns.Binary
