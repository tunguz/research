import Turns.ReversalPolesBridge
import Turns.ReversalProjectionProjectChart

/-! # The transformed projection chart over the Laurent phase ring -/
noncomputable section
namespace Turns.Reversal.Straight.Flux.Old
open Infinity.Jet

variable (K : Type*) [Field K]

abbrev s : Tensor.State (Graded (Phase K)) :=
  Transform.second (x K) (param K 0) (param K 1) (param K 2) (param K 3) (param K 4)
    (scal K (1/2))

abbrev i (m N : ℕ) (j : Fin 3) : Tensor.Site (Graded (Phase K)) :=
  Transform.phase (x K) (W K) (U K) (Ui K) m N j

theorem active (m N : ℕ) (j : Fin 3) : (i K m N j).active ↔ j.val < m := by
  unfold i Transform.phase
  dsimp only
  split <;> simp_all

end Turns.Reversal.Straight.Flux.Old
