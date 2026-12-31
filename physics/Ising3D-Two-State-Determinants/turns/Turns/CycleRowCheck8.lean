import Turns.CycleRowCheck

namespace Turns.CycleRow.Fast
open CycleFinite (rows)
open Residue (row rootExponent)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem check8 : row rows 8 ^ rootExponent 8 = reduce (T 8) := by
  exact ordinary_congruent (n:=8) (by decide) (by decide) (k:=16)
    (packed 9 42 8) (packed_ok 9 42 8 (by decide) (by decide)) (by decide +kernel)

end Turns.CycleRow.Fast
