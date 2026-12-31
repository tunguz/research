import Turns.ReversalProjectionFluxCancel

/-! # Regularity of inverse normalization factors -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
variable {A : Type*} [CommRing A] {a b : Graded A}

theorem inv_at_of_close (ha : Close 1 a 1) (h : a*b = 1) : At 0 b := by
  refine At.cancel_right (g := a) ?_ ha
  rw [mul_comm, h]
  exact At.one

end Turns.Reversal.Straight.Flux
