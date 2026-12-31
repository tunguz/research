import Turns.ReversalStraightLimitConstruct

/-! # Specialization of the integral divided derivative

For the canonical sixfold orbit quotient, specialization holds also when the
target ring has characteristic three. The proof maps the marked expression
itself, without cancelling any factors in the target.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

theorem map_projected (P : Series A) :
    PowerSeries.map φ (projected P) = projected (change φ P) := by
  ext n
  rw [coeff_map,projected,projected,coeff_mk,coeff_mk,origin_def,origin_def,change,
    coeff_map,AddMonoidAlgebra.coeff_mapRingHom]

theorem map_V {P : Series A} (hp : constantCoeff P = 1) :
    PowerSeries.map φ (V P) = V (change φ P) := by
  rw [← euler_norm hp,map_euler _ (normSeries_constant _),map_normSeries,
    euler_norm (change_one φ hp)]

theorem change_inv {P : Series A} (hp : constantCoeff P = 1) :
    change φ (invOfUnit P 1) = invOfUnit (change φ P) 1 := by
  have hc := change_one φ hp
  apply (isUnit_iff_constantCoeff.mpr (hc.symm ▸ isUnit_one) :
    IsUnit (change φ P)).mul_right_cancel
  rw [← map_mul,invOfUnit_mul _ _ hp,invOfUnit_mul _ _ hc,map_one]

theorem change_mark (r D c : A) :
    change φ (Orbit.mark r D c) = Orbit.mark (φ r) (φ D) (φ c) := by
  have he (s : Site) : change φ (Orbit.ray r s) = Orbit.ray (φ r) s := by
    rw [Orbit.ray,Orbit.ray,change,map_mul,map_C,map_X,AddMonoidAlgebra.mapRingHom_single]
  simp only [Orbit.mark,map_sub,map_mul,map_pow,map_ofNat,change_shift,change_L,map_add,he]

theorem dividedEuler_map (r D E c : A) :
    PowerSeries.map φ (dividedEuler r D E c) =
      dividedEuler (φ r) (φ D) (φ E) (φ c) := by
  have hp2 (d b : A) : change φ (P2 r d b) = P2 (φ r) (φ d) (φ b) := by
    simp only [P2,map_sub,map_mul,map_pow,change_L,change_shift]
  have hp3 : change φ (P3 r D c) = P3 (φ r) (φ D) (φ c) := by
    simp only [P3,map_add,map_sub,map_mul,map_pow,map_ofNat,change_L,change_shift]
  simp only [dividedEuler,map_add,map_mul,map_sub,map_ofNat,map_projected,
    map_V φ (P2_one _ _ _),map_V φ (L_one _ _ _),change_mark,change_inv φ (P3_one _ _ _),
    change_L,hp2,hp3]

theorem dividedPoly_exact (r D E c : A) (n : ℕ) :
    (dividedPoly r D c n).eval E = coeff (2*n) (dividedEuler r D E c) := by
  change (Polynomial.evalRingHom E) (coeff (2*n) _) = _
  rw [← coeff_map,dividedEuler_map]
  simp

theorem dividedPoly_specialize {E D : A} (he : φ E = φ D) (r c : A) (n : ℕ) :
    φ ((dividedPoly r D c n).eval E) =
      coeff (2*n) (dividedEuler (φ r) (φ D) (φ D) (φ c)) := by
  rw [dividedPoly_exact,← coeff_map,dividedEuler_map,he]

theorem dividedPoly_reduction [IsDomain A] [CharZero A] {K : Type*} [Field K] [CharP K 3]
    (φ : A →+* K)
    {E D : A} (he : φ E = φ D) (r c : A) (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 6) :
    φ ((dividedPoly r D c n).eval E) = lowRow ((φ r)^2) (φ D) (φ c) n := by
  rw [dividedPoly_specialize φ he,
    ← dividedPoly_specialize (φ := φ) (D := D) (E := D) rfl,
    row φ hl hu (dividedPoly_straight hl hu),map_pow]

end Turns.Reversal.Straight.Boundary
