import Turns.ReversalStraightLimitDivide

/-! # Evaluating the divided rows and specializing the full norm -/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open PowerSeries
variable {A B : Type*} [CommRing A] [CommRing B] {r R D E c : A}
    {N : (Polynomial A)⟦X⟧} {N' : A⟦X⟧}

/-- No degree bound is necessary for existence, and no division is made. -/
theorem ProjectedNorm.divided_all
    (h : ProjectedNorm (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) N)
    (m : ℕ) : ∃ W : Polynomial A, 6 * W = coeff m (euler N) :=
  ⟨_,h.all_coeffs m⟩

/-- Specialization to the five rows used in the residue calculation. -/
theorem ProjectedNorm.divided
    (h : ProjectedNorm (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) N)
    {n : ℕ} (_hl : 2 ≤ n) (_hu : n ≤ 6) :
    ∃ W : Polynomial A, 6 * W = coeff (2*n) (euler N) :=
  h.divided_all (2*n)

theorem ProjectedNorm.straight [IsDomain A] [CharZero A]
    (h : ProjectedNorm (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) N)
    (hr : r^2 = R) {W : Polynomial A} {n : ℕ} (hl : 2 ≤ n) (hu : n ≤ 6)
    (hw : 6*W = coeff (2*n) (euler N)) : 6*W.eval D = sixDerivative R D c n := by
  have hp : ProjectedNorm r D D c (PowerSeries.map (Polynomial.evalRingHom D) N) := by
    simpa only [Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X] using
      h.map (Polynomial.evalRingHom D)
  have he := congrArg (Polynomial.evalRingHom D) hw
  rw [map_mul,map_ofNat,← coeff_map,map_euler _ h.constant] at he
  have hm := (projected_iff r D c _).mp hp
  have hc := hp.constant
  have hd : euler (PowerSeries.map (Polynomial.evalRingHom D) N) *
      PowerSeries.map (Polynomial.evalRingHom D) N =
      X * derivative (PowerSeries.map (Polynomial.evalRingHom D) N) := by
    rw [euler,mul_assoc,mul_assoc,invOfUnit_mul _ _ hc,mul_one]
  rw [hm.sixDerivative_eq hc hd n (by omega) hu,hr] at he
  exact he

theorem ProjectedNorm.specialize
    (h : ProjectedNorm (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) N)
    (φ : A →+* B) (he : φ E = φ D)
    (hN' : PowerSeries.map φ N' = PowerSeries.map (φ.comp (Polynomial.evalRingHom E)) N) :
    LimitNorm (φ r) (φ D) (φ c) (PowerSeries.map φ N') := by
  rw [hN', ← projected_iff]
  simpa only [RingHom.comp_apply,Polynomial.coe_evalRingHom,Polynomial.eval_C,
    Polynomial.eval_X,he] using h.map (φ.comp (Polynomial.evalRingHom E))

end Turns.Reversal.Straight.Boundary
