import Turns.ReversalStraightGrowthTensor

/-! # Variables present on active and passive axes in the finite jet -/
namespace Turns.Reversal.Straight.Flux
open Infinity.Jet

def Valid (m : ℕ) (u : Index) : Prop :=
  ∀ j : Fin 3, if j.val < m then u (wi j) = 0 else u (vi j) = 0 ∧ u (zi j) = 0

end Turns.Reversal.Straight.Flux
