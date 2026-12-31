import Turns.ReversalProjectionInject

/-! # Taking the graded total before or after Euler differentiation -/
noncomputable section
namespace Turns.ReversalMixed.Raw
open PowerSeries Reversal.ProjectionMoments.Pole Projection Projection.Mixed

variable {R : Type*} [CommRing R] [Algebra ℚ R] (M B P E Q : R)

abbrev Cube (R : Type*) [CommRing R] := R⟦X⟧⟦X⟧⟦X⟧
def embed : R →+* Cube R := C.comp (C.comp C)

def complete (a b c : ℕ) :=
  slice c (slice b (slice a (Explicit.full (embed M) (embed B) (C (C X)) (C X)
    (X*embed P) (X*embed E) (X*embed Q) (a+b+c))))

theorem complete_eq (a b c : ℕ) :
    complete M B P E Q a b c =
      total (row M B P E Q 0 (a,b,c)) (row M B P E Q 1 (a,b,c))
        (row M B P E Q 2 (a,b,c)) (row M B P E Q 3 (a,b,c)) := by
  ext1 n
  simp only [complete,row,slice_coeff,packed,Explicit.full_formula,total,map_add,
    PowerSeries.coeff_ofNat_mul,embed,RingHom.comp_apply]

theorem coeff_thermal (n a b c : ℕ) :
    coeff n (total (eRow M B P E Q 0 (a,b,c)) (eRow M B P E Q 1 (a,b,c))
        (eRow M B P E Q 2 (a,b,c)) (eRow M B P E Q 3 (a,b,c))) =
      (n:R) * coeff n (complete M B P E Q a b c) := by
  rw [complete_eq]
  have h (f : R⟦X⟧) : coeff n (X * d⁄dX f) = (n:R)*coeff n f := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring
  simp only [total,eRow,map_add,PowerSeries.coeff_ofNat_mul,h]
  ring

variable [IsDomain R]

theorem cubeCharZero (R : Type*) [CommRing R] [Algebra ℚ R] [IsDomain R] :
    CharZero (FractionRing (Cube R)) := by
  let φ := algebraMap (Cube R) (FractionRing (Cube R))
  exact charZero_of_injective_ringHom (φ.comp (algebraMap ℚ (Cube R))).injective

attribute [local instance] cubeCharZero

def ScalarOver (R : Type*) [CommRing R] [Algebra ℚ R] [IsDomain R] :=
  ScalarLaw (FractionRing (Cube R))

theorem scalarOver_of_law (R : Type*) [CommRing R] [Algebra ℚ R] [IsDomain R]
    (law : ScalarLaw (FractionRing (Cube R))) : ScalarOver R := law

theorem lift_cube (law : ScalarOver R) (v : R) (hv : 2*v = 1)
    (n N : ℕ) (hn : 0 < n) :
    (n:Cube R) * coeff n (Explicit.full (embed M) (embed B) (C (C X)) (C X)
       (X*embed P) (X*embed E) (X*embed Q) N) =
    -6 * coeff N (geom X (C (C X)) (C X)
      (MvPolynomial.map embed (column v M B P E Q n))) := by
  rw [col_map]
  refine scalar_lift (L := FractionRing (Cube R)) law (algebraMap _ _)
    (IsFractionRing.injective _ _) _ _ _ _ _ _ _ _ _ ?_ ?_ _ _ hn
  · simpa only [map_mul,map_ofNat,map_one] using congrArg (embed (R := R)) hv
  · intro h
    have hx := congrArg (fun y : Cube R => constantCoeff (constantCoeff y)) h
    simp only [constantCoeff_C,map_zero] at hx
    exact X_ne_zero hx

end Turns.ReversalMixed.Raw
