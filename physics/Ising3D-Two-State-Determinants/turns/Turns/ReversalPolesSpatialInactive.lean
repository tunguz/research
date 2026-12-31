import Turns.ReversalPolesSpatialInactiveFactors
import Turns.ReversalPolesRead

/-! # Extraction of the inactive-axis moments

Only the zero spatial mode survives a test supported on the active
coordinates. The test at that mode is precisely the original ray
coefficient at half the longitudinal step degree.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries ProjectionMoments

variable (K : Type*) [CommRing K] (m : ℕ) (u : Mark.Deg)
  (hu : ∀ i : Fin 3, i.val < m → u.2.2 i = 0)

include hu

theorem select_zero (e : Exponents) (he : passive m e) (hne : e ≠ 0) :
    select e (axisProduct K u) = 0 := by
  rw [select_product]
  by_cases ha : e.1 = 0
  · by_cases hb : e.2.1 = 0
    · have hc : e.2.2 ≠ 0 := fun h => hne (Prod.ext ha (Prod.ext hb h))
      have hm : 2 < m := Nat.le_of_not_gt (mt he.2.2 hc)
      rw [hu 2 hm, Spatial.phase_zero, project_one_ne _ hc, mul_zero, mul_zero]
    · have hm : 1 < m := Nat.le_of_not_gt (mt he.2.1 hb)
      rw [hu 1 hm, Spatial.phase_zero, project_one_ne _ hb, mul_zero, zero_mul, mul_zero]
  · have hm : 0 < m := Nat.le_of_not_gt (mt he.1 ha)
    rw [hu 0 hm, Spatial.phase_zero, project_one_ne _ ha, zero_mul, zero_mul, mul_zero]

theorem axes_zero (e : Exponents) (he : passive m e) (hne : e ≠ 0) (j : ℤ) :
    ((axes K m u).coeff j).coeff e = 0 := by
  rw [axes_eq K m u hu, hahn_coeff, ← select_coeff, select_zero K m u hu e he hne]
  simp

theorem axes_coeff (j : ℤ) :
    ((axes K m u).coeff (2*j)).coeff 0 =
      if 0 ≤ j then MvPolynomial.C (coeff j.toNat (Mark.Projection.ray K u)) else 0 := by
  rw [axes_eq K m u hu, hahn_coeff]
  by_cases hj : 0 ≤ j
  · rw [ite_eq_left (by omega : 0 ≤ 2*j), ite_eq_left hj, ← select_coeff, select_ray,
      show (2*j).toNat = 2*j.toNat by omega, coeff_expand_mul]
  · rw [ite_eq_right (by omega : ¬ 0 ≤ 2*j), ite_eq_right hj]

end Turns.Reversal.Straight.Flux
