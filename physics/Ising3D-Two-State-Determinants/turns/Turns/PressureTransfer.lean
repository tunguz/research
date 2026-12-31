import Turns.Pressure
import Turns.PressureTransferSeven
import Turns.PressureTransferEight
import Ising.PaperII.Cubic.Lattices.Bridge

/-! # Verified isotropic transfer coefficients of the cubic Ising pressure -/

namespace Turns.Pressure

/-- The kernel computation returns `n f_(2n)` as an integer. -/
theorem coeff_transfer (n : ℕ) (hn : 0 < n) : (n : ℚ) * coeff (2 * n) = (transfer n : ℚ) := by
  rw [coeff, series, ← Ising3D.cubAB_F3_eq]
  exact transfer_eq n hn

theorem coeff_fourteen : coeff 14 = 319170 := by
  have h := coeff_transfer 7 (by decide)
  rw [transfer_seven] at h
  norm_num at h
  linarith

theorem coeff_sixteen : coeff 16 = 18059031 / 4 := by
  have h := coeff_transfer 8 (by decide)
  rw [transfer_eight] at h
  norm_num at h
  linarith

end Turns.Pressure
