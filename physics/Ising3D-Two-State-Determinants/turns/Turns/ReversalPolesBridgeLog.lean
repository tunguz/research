import Turns.ReversalPolesBridgeOld
import Turns.ReversalPolesBridgeGeneric

/-! # The first chart evaluates to the finite determinant logarithm -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity.Jet.Transform

variable (K : Type*) [Field K] [CharZero K]

theorem old_eq (m N : ℕ) :
    old K m N = logN N
      (Infinity.Jet.Adjust.det
        (second (x K) (param K 0) (param K 1) (param K 2) (param K 3) (param K 4)
          (scal K (1/2)))
        (phase (x K) (W K) (U K) (Ui K) m N 0)
        (phase (x K) (W K) (U K) (Ui K) m N 1)
        (phase (x K) (W K) (U K) (Ui K) m N 2)) := by
  have hh : 2 * scal K (1/2) = 1 := by
    rw [← map_ofNat (scal K) 2,← map_mul,show (2:K)*(1/2)=1 by norm_num,map_one]
  exact project_log_chart (scal K) (x K) _ _ _ _ _ _ (W K) (U K) (Ui K) hh m N

end Turns.Reversal.Straight.Flux
