import Turns.CycleRowCheck

namespace Turns.CycleRow.Fast
open CycleFinite (rows)
open Residue (row rootExponent)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem check4 : row rows 4 ^ rootExponent 4 = reduce (T 4) := by
  exact ordinary_congruent (n:=4) (by decide) (by decide) (k:=11)
    (packed 5 22 4) (packed_ok 5 22 4 (by decide) (by decide)) (by decide +kernel)

end Turns.CycleRow.Fast
