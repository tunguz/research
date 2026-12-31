import Turns.ReversalPolesBridge
import Turns.ReversalProjectionProjectChart

/-! # The finite transformed logarithm in the common graded Laurent ring -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity.Jet.Transform

variable (K : Type*) [Field K] [CharZero K]

def old (m N : ℕ) : Graded (Phase K) :=
  project (scal K) (x K)
    (Infinity.Jet.Transform.chart (x K) (param K 0) (param K 1) (param K 2) (param K 3) (param K 4)
      (scal K (1/2)) (W K) (U K) (Ui K))
    (Infinity.Jet.logarithm K m N)

end Turns.Reversal.Straight.Flux
