import Turns.ReversalPolesCases

/-! # The repeated pole above the characteristic-three residue -/
noncomputable section
namespace Turns.Reversal.Poles
open Walk

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Second pole with the eigenvalue midpoint normalized exactly. -/
structure RepeatInput (Q : ℚ) (s : K) (A B D : Mat K) : Prop where
  rows : Rows Q s A B D
  ne : s ≠ 0
  small : ‖s‖ < 1
  diff : A.trace - D.trace = 2
  a : ‖A.trace - 1‖ < 1
  b : ‖B.trace‖ < 1
  d : ‖A.det‖ < 1
  e : ‖B.det‖ < 1
  g : ‖(A*B).trace‖ < 1
  i : ‖(B*D).trace‖ < 1
  J : ‖(A-D).det - 1‖ < 1

end Turns.Reversal.Poles
