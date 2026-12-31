import Ising.PaperII.Pressure.LeeYang.Magnetization
import Magnetization.FieldSeries

/-!
# Magnetization on an even torus

LLQS identify the field derivative of the finite pressure both as a spin
expectation and as a series of folded moments. The series controls the
constant mode of the spin covariance.
-/

namespace Magnetization
open Ising3D

/-- The side length is even and at least four, as in Appendix A. -/
noncomputable def torusMag (K : ℝ) (N : ℕ) : ℝ → ℝ :=
  deriv (p2E_psi (2 * (N + 2)) K)

/-- Identify the finite derivative with the Gibbs mean of the total spin per site. -/
theorem torusMag_eq (K : ℝ) (N : ℕ) :
    torusMag K N = p2E_mag (2 * (N + 2)) K := by
  exact funext fun h => p2E_deriv_psi (2 * (N + 2)) K h

theorem torusMag_differentiable (K : ℝ) (N : ℕ) :
    Differentiable ℝ (torusMag K N) := by
  rw [torusMag_eq]
  exact fun h => (p2E_hasDerivAt_mag_variance _ K h).differentiableAt

theorem torusMag_eq_series {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    torusMag K N = fieldSeries (p2E_mom (2 * (N + 2)) K) := by
  exact funext fun h => (p2E_magfinite (2 * (N + 2)) K hK h).2.deriv

theorem torusMag_pos {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (N : ℕ) :
    0 < torusMag K N h := by
  rw [torusMag_eq_series hK, fieldSeries]
  have ht : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hh) (Real.cosh_pos h)
  refine mul_pos ht (add_pos_of_pos_of_nonneg one_pos ?_)
  exact tsum_nonneg fun n => mul_nonneg (p2E_mom_nonneg _ _ hK _) (by positivity)

theorem torusMag_le_one (K : ℝ) (N : ℕ) (h : ℝ) : torusMag K N h ≤ 1 := by
  rw [torusMag_eq]
  exact p2E_mag_le_one _ K h

theorem abs_torus_moment {K : ℝ} (hK : 0 ≤ K) (N n : ℕ) :
    |p2E_mom (2 * (N + 2)) K n| ≤ 1 := by
  rw [abs_of_nonneg (p2E_mom_nonneg (2 * (N + 2)) _ hK n)]
  exact p2E_mom_le_one _ _ hK n

/-- Control of the constant mode using only the folded moment expansion. -/
theorem torusSusceptibility_bound {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (N : ℕ) :
    h * deriv (torusMag K N) h ≤ torusMag K N h := by
  rw [torusMag_eq_series hK]
  exact fieldSeries_bound (abs_torus_moment hK N) (p2E_mom_nonneg _ _ hK) hh

end Magnetization
