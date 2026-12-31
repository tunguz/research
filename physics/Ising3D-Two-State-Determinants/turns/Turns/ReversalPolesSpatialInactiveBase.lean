import Turns.ReversalPolesBridgeMark

/-! # The inactive-axis factors after marking -/
noncomputable section
namespace Turns.Reversal.Straight.Flux

def axes (K : Type*) [CommRing K] (m : ℕ) (u : Mark.Deg) : LaurentSeries (Phase K) :=
  (1-(x K).val)^u.2.1 * ∏ j, (markAxis K m j ^ u.2.2 j).val

end Turns.Reversal.Straight.Flux
