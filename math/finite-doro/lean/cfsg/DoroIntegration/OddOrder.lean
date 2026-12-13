import DoroPilot.InvolutionFusion
import CFSG.FeitThompson.OddOrderTheorem

/-! The simple-group even-order corollary of Feit–Thompson. -/

namespace Doro.Imported

theorem evenOrder : SimpleEvenOrder :=
  simpleEvenOrder_of_odd_solvable CFSG.FeitThompson.isSolvable_of_odd_natCard

end Doro.Imported
