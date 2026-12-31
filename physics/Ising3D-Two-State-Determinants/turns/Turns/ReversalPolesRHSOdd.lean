import Turns.ReversalWalkTensorTrace
import Turns.ReversalWalkSmall

/-! # Vanishing at odd bond degrees in the pressure identity -/
namespace Turns.ReversalMixed.RHS
open PowerSeries

theorem odd_log {R : Type*} [CommRing R] [Algebra ℚ R]
    (p : Fin 9 → R) (n : ℕ) :
    (coeff (2*n+1) (logOf (ReversalTensor.series p))).coeff 0 = 0 := by
  have hu : IsUnit (↑(2*n : ℕ) + 1 : R) := by
    simpa only [map_add, map_natCast, map_one] using
      (isUnit_iff_ne_zero.mpr (by positivity : (↑(2*n : ℕ) + 1 : ℚ) ≠ 0)).map (algebraMap ℚ R)
  apply hu.mul_left_cancel
  rw [ReversalTensor.coeff_log_series, Reversal.T_odd _ (by omega), MvPolynomial.eval₂_zero,
    mul_zero, mul_zero]

end Turns.ReversalMixed.RHS
