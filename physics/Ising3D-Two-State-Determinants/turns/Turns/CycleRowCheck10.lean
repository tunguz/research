import Turns.CycleRowCheck
import Turns.CycleRowQuick

namespace Turns.CycleRow.Fast
open CycleFinite (rows)
open Residue (row rootExponent)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem check10 : row rows 10 ^ rootExponent 10 = reduce (T 10) := by
  exact ordinary_congruent (n:=10) (by decide) (by decide) (k:=17)
    (evaluate 11 41 10 (c 11 41) (d 11 41)) (evaluate_ok 11 41 10 _ _ (RingHom.id _) rfl rfl rfl rfl (rep_c _ _) (rep_d _ _) (by decide) (by decide)) (by decide +kernel)

end Turns.CycleRow.Fast
