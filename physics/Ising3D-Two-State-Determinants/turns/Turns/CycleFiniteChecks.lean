import Turns.CycleFiniteSound
import Turns.CycleFiniteFormula

/-!
# Eighteen explicit combinations in the kernel

The bounds are sizes of the binary lanes and logarithms of the number
of lanes. A too-small bound causes the check to fail. The six larger
unit tests run sequentially to limit peak memory.
-/
namespace Turns.CycleFinite

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checkNo1X :
    (identity 15 0 cofsNo1X (zeroGoal X₁)).check 22 18 = true := by
  decide +kernel

theorem checkNo1Y :
    (identity 15 0 cofsNo1Y (zeroGoal Y₁)).check 22 18 = true := by
  decide +kernel

theorem checkYes1A :
    (identity 22 0 cofsYes1A (nzGoal A 2)).check 29 19 = true := by
  decide +kernel

theorem checkYes1B :
    (identity 22 0 cofsYes1B (nzGoal B 1)).check 29 19 = true := by
  decide +kernel

theorem checkYes1X :
    (identity 22 0 cofsYes1X (nzGoal X₁ 2)).check 29 19 = true := by
  decide +kernel

theorem checkYes1Y :
    (identity 22 0 cofsYes1Y (nzGoal Y₁ 1)).check 29 19 = true := by
  decide +kernel

theorem checkNo2X :
    (identity 15 0 cofsNo2X (zeroGoal X₁)).check 22 18 = true := by
  decide +kernel

theorem checkNo2Y :
    (identity 15 0 cofsNo2Y (zeroGoal Y₁)).check 22 18 = true := by
  decide +kernel

theorem checkYes2A :
    (identity 22 0 cofsYes2A (nzGoal A 2)).check 29 19 = true := by
  decide +kernel

theorem checkYes2B :
    (identity 22 0 cofsYes2B (nzGoal B 1)).check 29 19 = true := by
  decide +kernel

theorem checkYes2X :
    (identity 22 0 cofsYes2X (nzGoal X₁ 2)).check 29 19 = true := by
  decide +kernel

theorem checkYes2Y :
    (identity 22 0 cofsYes2Y (nzGoal Y₁ 1)).check 29 19 = true := by
  decide +kernel

theorem checkUnit1 :
    (identity 24 1 cofsUnit1 unitGoal).check 33 23 = true := by
  decide +kernel

theorem checkUnit2 :
    (identity 24 2 cofsUnit2 unitGoal).check 33 23 = true := by
  decide +kernel

theorem checkUnit4 :
    (identity 24 4 cofsUnit4 unitGoal).check 33 23 = true := by
  decide +kernel

theorem checkUnit5 :
    (identity 24 5 cofsUnit5 unitGoal).check 33 23 = true := by
  decide +kernel

theorem checkUnit7 :
    (identity 24 7 cofsUnit7 unitGoal).check 33 23 = true := by
  decide +kernel

theorem checkUnit8 :
    (identity 24 8 cofsUnit8 unitGoal).check 33 23 = true := by
  decide +kernel

end Turns.CycleFinite
