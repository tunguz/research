import Turns.ReversalPolesSpatialRead
import Turns.ReversalPolesSpatialInactive

/-! # The complete marked straight observation

A single phase specialization handles all four active ranks. The support
theorem makes the active rank restriction automatic, and the kernel
degree forces the cutoff from the sixth parameter alone.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset

theorem marked_read {K : Type*} [NormedField K] (n N t : ℕ) (b : Exp) (hn : b 5 < N) :
    ∑ m ∈ range 4, ct m b n (marked K m N t) =
      Infinity.moment (Mark.Projection.row K N t) b n := by
  rw [Mark.Projection.moment_row]
  refine sum_congr rfl fun m _ => mark_sector_read m n N t b hn ?_
  intro u hu
  exact ⟨axes_zero K m u hu, axes_coeff K m u hu⟩

end Turns.Reversal.Straight.Flux
