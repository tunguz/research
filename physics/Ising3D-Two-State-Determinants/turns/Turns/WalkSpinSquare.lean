import Turns.Spin

/-! The trace of a single oriented elementary square in the reduced spinor model. -/

namespace Turns.Spin

theorem plaquette_trace (a m n d : ℂ) :
    (chain (reduced a m n d) (0, true) (0, true) [(1, true), (0, false), (1, false)]).trace =
      -8 * (m ^ 4 - 6 * m ^ 2 * (n ^ 2 + d ^ 2) + (n ^ 2 + d ^ 2) ^ 2) := by
  simp [chain, reduced, block, turn, U, axis, Matrix.one_fin_two, Matrix.trace_fin_two]
  ring_nf
  rw [Complex.I_sq, Complex.I_pow_four]
  ring

end Turns.Spin
