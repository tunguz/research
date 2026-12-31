import Turns.CycleRowQuick
import Turns.CycleRowSubInput
import Turns.CycleRowSubValues

/-! # Pointwise checks in the two interpolation parameters

Each check compares two packed polynomials in four variables of
degree 14. The first variable is implicit and 4096 lanes cover all
15³ possible combinations of the other three exponents. -/

namespace Turns.CycleRow.Fast
open CycleFinite (maskCheck)

noncomputable def grid (i : Fin 8) (j : Fin 15) : Bool :=
  let cc := lin 15 66 j
  let dd := quad 15 66 i
  let v := plus (evaluate 15 66 14 cc dd) (neg (subPackRow 15 66 14 cc dd))
  Nat.blt v.2 (2^66) && maskCheck 66 12 v.1

end Turns.CycleRow.Fast
