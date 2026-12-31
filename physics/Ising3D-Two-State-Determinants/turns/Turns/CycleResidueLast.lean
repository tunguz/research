import Turns.CycleResidueFinite
import Turns.CycleRowCheck10

namespace Turns.CycleResidue

theorem exclude_of_fourteen {q : ℚ} (hq : q ≠ 0)
    (h14 : Residue.row CycleFinite.rows 14 ^ Residue.rootExponent 14 =
      CycleRow.reduce (CycleRow.T 14)) : ¬ CyclicOver q :=
  exclude_of_two_rows hq CycleRow.Fast.check10 h14

end Turns.CycleResidue
