import Magnetization.Activity
import Magnetization.CertificateTheorem

/-! # Converting the growth theorem to the LLQS normalization -/
open IsingGalois Polynomial
noncomputable section
namespace Magnetization

theorem aeval_amplitude (j : ℕ) (z : ℂ) :
    aeval z (amplitude j) = 2 * aeval z (G j) := by
  rw [amplitude, map_smul, Algebra.smul_def, map_ofNat, aeval_def, eval₂_map, aeval_def]
  congr 2

theorem complex_temperature : ComplexTemperature := by
  intro j hj Y hY
  rw [aeval_amplitude, norm_mul, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (Certificate.G_growth hj hY) (by norm_num)

end Magnetization
