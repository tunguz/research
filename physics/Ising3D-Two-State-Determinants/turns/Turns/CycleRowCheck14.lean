import Turns.CycleRowGridSound
import Turns.CycleRowInterpTri
import Turns.CycleRowSubInjective
import Turns.CycleRowCheck
import Turns.CycleRowGrid0
import Turns.CycleRowGrid1
import Turns.CycleRowGrid2
import Turns.CycleRowGrid3

/-! # Verification of cyclic row 14 by weighted triangular interpolation

There are 64 nodes, fifteen at the first quadratic value, thirteen
at the next, down to a single node at the eighth quadratic value.
Each equality is checked over the polynomial ring in a,b,x,y.
-/

namespace Turns.CycleRow.Fast
open MvPolynomial (X)
open CycleFinite (rows)
open Residue (row rootExponent)

set_option maxHeartbeats 2000000

theorem triangle_ok (i : Fin 8) (j : Fin 15) (h : 2 * i.val + j.val ≤ 14) :
    grid i j = true := by
  fin_cases i <;> fin_cases j
  · exact node_0_0
  · exact node_0_1
  · exact node_0_2
  · exact node_0_3
  · exact node_0_4
  · exact node_0_5
  · exact node_0_6
  · exact node_0_7
  · exact node_0_8
  · exact node_0_9
  · exact node_0_10
  · exact node_0_11
  · exact node_0_12
  · exact node_0_13
  · exact node_0_14
  · exact node_1_0
  · exact node_1_1
  · exact node_1_2
  · exact node_1_3
  · exact node_1_4
  · exact node_1_5
  · exact node_1_6
  · exact node_1_7
  · exact node_1_8
  · exact node_1_9
  · exact node_1_10
  · exact node_1_11
  · exact node_1_12
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact node_2_0
  · exact node_2_1
  · exact node_2_2
  · exact node_2_3
  · exact node_2_4
  · exact node_2_5
  · exact node_2_6
  · exact node_2_7
  · exact node_2_8
  · exact node_2_9
  · exact node_2_10
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact node_3_0
  · exact node_3_1
  · exact node_3_2
  · exact node_3_3
  · exact node_3_4
  · exact node_3_5
  · exact node_3_6
  · exact node_3_7
  · exact node_3_8
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact node_4_0
  · exact node_4_1
  · exact node_4_2
  · exact node_4_3
  · exact node_4_4
  · exact node_4_5
  · exact node_4_6
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact node_5_0
  · exact node_5_1
  · exact node_5_2
  · exact node_5_3
  · exact node_5_4
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact node_6_0
  · exact node_6_1
  · exact node_6_2
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact node_7_0
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem check14 : row rows 14 ^ rootExponent 14 = reduce (T 14) := by
  rw [rootExponent, ite_eq_right (by decide : ¬ 3 ∣ 14), pow_one, reduce_T,
    row, ite_eq_right (by decide : ¬ 14 = 6)]
  symm
  have hp := packed_ok 15 66 14 (by decide) (by decide)
  have hq := packRow_valid 15 66 14 (by decide)
  apply Valid.interpolateTri hp hq (by decide) Q Q_injective L L_injective
  intro i j h
  exact node_ok i j (triangle_ok i j h)

end Turns.CycleRow.Fast
