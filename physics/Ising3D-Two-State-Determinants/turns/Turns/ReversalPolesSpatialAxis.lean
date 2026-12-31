import Turns.ReversalRepeatDegreeValid
import Turns.ReversalProjectionMoments

/-! # Symmetric phase moments on the three independent axes

The three exponents may be arbitrary integers. The expansion parameter
on each axis records the square of the original step variable.
-/
noncomputable section
namespace Turns.Reversal.Spatial
open RepeatDegree Reversal.ProjectionMoments PowerSeries Axis

variable (R : Type*) [CommRing R]

theorem phase_zero : symPhase R 0 = 1 := by
  simpa only [Int.cast_zero, Int.ofNat_zero, pow_zero] using symPhase_nat (R := R) 0

theorem phase_unit : symPhase R 1 = Y := by
  have hf : ProjectionMoments.factor R 1 = 1-X := by
    simpa using ProjectionMoments.factor_nat (R := R) 1
  rw [symPhase, hf, Y]

theorem phase_inverse : symPhase R (-1) = Yinv := by
  have h : symPhase R (-1) * (Y : AxisSeries R) = 1 := by
    simpa [phase_unit] using symPhase_inverse (R := R) 1
  calc
    _ = symPhase R (-1) * (Y * Yinv) := by rw [Y_mul_Yinv, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

theorem ct_phase (a : ℤ) :
    projectAxis (symPhase R a) = PowerSeries.expand 2 (by decide) (omegaSeries R a) := by
  ext1 n
  rw [projectAxis, coeff_mk]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [coeff_expand_mul, omegaSeries, coeff_mk]
  · rw [omega_odd, coeff_expand_of_not_dvd _ _ _ (by omega)]

theorem ct_phases (a b c : ℤ) :
    ct3 (ax 0 (symPhase R a) * ax 1 (symPhase R b) * ax 2 (symPhase R c)) =
      PowerSeries.expand 2 (by decide) (omegaSeries R a * omegaSeries R b * omegaSeries R c) := by
  have h (f g h : AxisSeries R) :
      ax 0 f * ax 1 g * ax 2 h = independentProduct f g h := by
    simp [ax, independentProduct, mul_assoc]
  rw [h, ct3, projectAxis_independentProduct, ct_phase, ct_phase, ct_phase,
    ← map_mul, ← map_mul, mul_assoc]

end Turns.Reversal.Spatial
