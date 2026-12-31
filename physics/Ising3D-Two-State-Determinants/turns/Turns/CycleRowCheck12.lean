import Turns.CycleRowCheck

namespace Turns.CycleRow.Fast
open CycleFinite (rows)
open Residue (row rootExponent)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem check12 : row rows 12 ^ rootExponent 12 = reduce (T 12) := by
  exact orbit_congruent (m:=4) (by decide) (k:=11)
    (spin 5 22 4) (spin_ok 5 22 4 (by decide) (by decide)) (by decide +kernel)

end Turns.CycleRow.Fast
