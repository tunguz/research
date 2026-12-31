import Turns.CycleRowCheck

namespace Turns.CycleRow.Fast
open CycleFinite (rows)
open Residue (row rootExponent)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem check24 : row rows 24 ^ rootExponent 24 = reduce (T 24) := by
  exact orbit_congruent (m:=8) (by decide) (k:=16)
    (spin 9 42 8) (spin_ok 9 42 8 (by decide) (by decide)) (by decide +kernel)

end Turns.CycleRow.Fast
