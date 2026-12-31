import Turns.ReversalPolesBridge

/-! # Inactive phase factors in the longitudinal Laurent variable

The spatial exponents are unchanged. Each nonnegative degree maps to
the same integer degree, with scalar coefficients sent to constant
polynomials in the five remaining parameters.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open ProjectionMoments PowerSeries

variable (K : Type*) [CommRing K]

def hahn : PowerSeries (Phases K) →+* LaurentSeries (Phase K) :=
  (HahnSeries.ofPowerSeries ℤ (Phase K)).comp
    (PowerSeries.map (AddMonoidAlgebra.mapRingHom Exponents MvPolynomial.C))

theorem hahn_coeff (p : PowerSeries (Phases K)) (j : ℤ) (e : Exponents) :
    ((hahn K p).coeff j).coeff e =
    if 0 ≤ j then MvPolynomial.C ((coeff j.toNat p).coeff e) else 0 := by
  change (((PowerSeries.map (AddMonoidAlgebra.mapRingHom Exponents MvPolynomial.C) p :
    PowerSeries (Phase K)) : LaurentSeries (Phase K)).coeff j).coeff e = _
  rw [PowerSeries.coeff_coe]
  by_cases hj : 0 ≤ j
  · rw [ite_eq_right (not_lt.mpr hj), ite_eq_left hj, coeff_map,
      AddMonoidAlgebra.coeff_mapRingHom, show j.natAbs = j.toNat by omega]
  · rw [ite_eq_left (lt_of_not_ge hj), ite_eq_right hj, AddMonoidAlgebra.coeff_zero]
    rfl

theorem hahn_X : hahn K X = HahnSeries.single 1 1 := by
  rw [hahn, RingHom.comp_apply, map_X, HahnSeries.ofPowerSeries_X]

theorem hahn_square : hahn K (X^2) = (x K).val := by
  rw [map_pow, hahn_X, sq, HahnSeries.single_mul_single, one_mul, x_val]
  rfl

theorem hahn_tau : hahn K (1-X^2) = 1-(x K).val := by
  rw [map_sub, map_one, hahn_square]

theorem hahn_phase (i : Fin 3) :
    hahn K (1+X^2-C (V i + ProjectionMoments.W i)*X) = 1+(x K).val-W K i := by
  rw [map_sub, map_add, map_one, hahn_square, map_mul, hahn_X]
  have h : hahn K (C (V i + ProjectionMoments.W i)) =
      HahnSeries.single 0 (V i + ProjectionMoments.W i) := by
    rw [hahn, RingHom.comp_apply, map_C, HahnSeries.ofPowerSeries_C]
    simp only [V, ProjectionMoments.W, map_add, AddMonoidAlgebra.mapRingHom_single, map_one]
    rw [← map_add HahnSeries.C]
    rfl
  rw [h, HahnSeries.single_mul_single, zero_add, mul_one, W]

end Turns.Reversal.Straight.Flux
