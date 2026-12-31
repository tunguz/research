import Turns.CycleTraceAxisCT
import Turns.CycleTraceWeight

/-!
# Three-axis extraction for a rooted trace word

The marked fast factor has a positive visit count at the marked axis.
The axis projection therefore applies to it as well as to the unmarked
factors. Independent axes then give the full Laurent kernel.
-/

namespace Turns.Precision

open Leading.TraceWord

theorem ct_eval_three {n : ℕ} (w : Word n) (d : Fin 3 → ℕ) :
    CycleBoth.ct (∏ j, Phase.evaluate ℤ j (a w j) (fastRoot w j)
      (slowPart (slowRoot w j) (b w j) (d j))) =
    ∏ j, Decay.expand (axisKernel w j (d j)) := by
  rw [CycleBoth.ct_axes _ (fun j => Phase.evaluate_onAxis j _ _ _ fastRoot_pos)]
  exact Finset.prod_congr rfl fun j _ => Phase.ct_evaluate j _ _ _ fastRoot_pos

theorem ct_eval_kernel (i : Index) :
    CycleBoth.ct (∏ j, Phase.evaluate ℤ j (a i.2.1.val j) (fastRoot i.2.1.val j)
      (slowPart (slowRoot i.2.1.val j) (b i.2.1.val j) (i.2.2 j))) =
    Decay.expand (kernel i) := by
  rw [ct_eval_three, kernel, map_prod]

end Turns.Precision
