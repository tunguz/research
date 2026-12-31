import Turns.SpinComputeBridge

/-!
# General spinor trace polynomials through degree sixteen

Each check recomputes a signed walk over the integers using balanced
base-2^80 digits. At order sixteen the index range includes 4625
positions. The per-row checks run sequentially to limit peak memory.
-/

namespace Turns.SpinCompute

set_option maxHeartbeats 0
set_option maxRecDepth 800000
set_option Elab.async false

theorem check4 : check 4 := by decide +kernel
theorem check6 : check 6 := by decide +kernel
theorem check8 : check 8 := by decide +kernel
theorem check10 : check 10 := by decide +kernel
theorem check12 : check 12 := by decide +kernel
theorem check14 : check 14 := by decide +kernel
theorem check16 : check 16 := by decide +kernel

theorem row_correct (a m n d : ℂ) (k : ℕ) (hk : 4 ≤ k) (he : Even k) (hb : k ≤ 16) :
    Walk.moment (Spin.reduced a m n d) k / 12 =
      MvPolynomial.aeval (atSpin a m n d) (Sparse.ev (row k)) := by
  apply verified a m n d (by omega) hb
  obtain ⟨j,rfl⟩ := he
  rcases show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check4
  · exact check6
  · exact check8
  · exact check10
  · exact check12
  · exact check14
  · exact check16

end Turns.SpinCompute
