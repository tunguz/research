import Turns.ReversalStraightLimitEval

/-!
# Canonical polynomial lift of the projected quotient

The denominator has constant coefficient one over every commutative ring.
Consequently the limiting quotient exists, is unique, and commutes with
an arbitrary ring homomorphism. Its divided rows use the polynomial
energy parameter before any specialization.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open PowerSeries LaurentNorm
variable {A B : Type*} [CommRing A] [CommRing B] {r D E c : A}

/-- The full top determinant, after applying all active differences. -/
theorem projected_norm_exists (r D E c : A) : ∃! N : A⟦X⟧, ProjectedNorm r D E c N := by
  let den := normSeries (P2 r D c)^6 * (normSeries (L r (D-E) 0)^2)^12
  let num := normSeries (P3 r D c) * normSeries (P2 r (D-E) (c+E))^6 *
          (normSeries (L r (D-2*E) 0) * normSeries (L r D 0))^12
  have hd : constantCoeff den = 1 := by simp [den,normSeries_constant]
  have hu : IsUnit den := isUnit_iff_constantCoeff.mpr (hd.symm ▸ isUnit_one)
  have hh : ∀ N, ProjectedNorm r D E c N ↔ N * den = num := by
    intro N
    rw [projected_general,mul_assoc]
  have hp : num * invOfUnit den 1 * den = num := by
    rw [mul_assoc,invOfUnit_mul _ _ hd,mul_one]
  exact ⟨_, (hh _).mpr hp, fun N h => hu.mul_right_cancel (((hh N).mp h).trans hp.symm)⟩

def topNorm (r D E c : A) : A⟦X⟧ := (projected_norm_exists r D E c).choose

theorem topNorm_spec (r D E c : A) : ProjectedNorm r D E c (topNorm r D E c) :=
  (projected_norm_exists r D E c).choose_spec.1

theorem ProjectedNorm.eq {N : A⟦X⟧} (h : ProjectedNorm r D E c N) :
    N = topNorm r D E c :=
  (projected_norm_exists _ _ _ _).unique h (topNorm_spec _ _ _ _)

theorem topNorm_map (φ : A →+* B) :
    PowerSeries.map φ (topNorm r D E c) = topNorm (φ r) (φ D) (φ E) (φ c) :=
  ((topNorm_spec r D E c).map φ).eq

def topPoly (r D c : A) : (Polynomial A)⟦X⟧ :=
  topNorm (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c)

theorem topPoly_eval : PowerSeries.map (Polynomial.evalRingHom E) (topPoly r D c) =
    topNorm r D E c := by
  simp only [topPoly,topNorm_map,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X]

/-- Canonical integral derivative row at every even bond degree, with the
energy variable retained. -/
def dividedPoly (r D c : A) (n : ℕ) : Polynomial A :=
  coeff (2*n) (dividedEuler (Polynomial.C r) (Polynomial.C D) Polynomial.X
    (Polynomial.C c))

theorem dividedPoly_spec (n : ℕ) :
    6 * dividedPoly r D c n = coeff (2*n) (euler (topPoly r D c)) :=
  (topNorm_spec _ _ _ _).all_coeffs (2*n)

theorem dividedPoly_eval (n : ℕ) :
    6 * (dividedPoly r D c n).eval E = coeff (2*n) (euler (topNorm r D E c)) := by
  have he := congrArg (Polynomial.evalRingHom E) (dividedPoly_spec (r := r) (D := D) (c := c) n)
  have hc : constantCoeff (topPoly r D c) = 1 := (topNorm_spec _ _ _ _).constant
  rw [map_mul,map_ofNat,← coeff_map,map_euler _ hc,topPoly_eval] at he
  exact he

theorem dividedPoly_straight [IsDomain A] [CharZero A] {n : ℕ} (hl : 2 ≤ n) (hu : n ≤ 6) :
    6 * (dividedPoly r D c n).eval D = sixDerivative (r^2) D c n :=
  (topNorm_spec _ _ _ _).straight rfl hl hu (dividedPoly_spec n)

theorem topNorm_specialize (φ : A →+* B) (he : φ E = φ D) :
    LimitNorm (φ r) (φ D) (φ c) (PowerSeries.map φ (topNorm r D E c)) := by
  rw [topNorm_map,he,← projected_iff]
  exact topNorm_spec _ _ _ _

end Turns.Reversal.Straight.Boundary
