import Turns.UnitIntegral
import Turns.CycleExceptNorm

/-!
# Multiplicative constant terms in every characteristic

Lift each nonzero scalar coefficient to its own variable over the integers.
In characteristic zero the recurrence has a unique solution. A map of rings
induces a substitution between the two polynomial lifts, even if some variables
become zero. This gives specialization without dividing in residue.
-/
noncomputable section
namespace Turns.LaurentNorm
open PowerSeries Walk
variable {R S : Type*} [CommRing R] [CommRing S]

abbrev Series (R : Type*) [CommRing R] := PowerSeries (Laurent R)
abbrev change (ρ : R →+* S) := PowerSeries.map (AddMonoidAlgebra.mapRingHom Site ρ)
def logarithmic (Q : Series R) := invOfUnit Q 1 * derivative Q
def ghost (Q : Series R) (n : ℕ) := (coeff n (logarithmic Q)).coeff 0

theorem dlog {Q : Series R} (hQ : constantCoeff Q = 1) :
    derivative Q = logarithmic Q * Q := by
  rw [logarithmic, mul_right_comm, invOfUnit_mul _ _ hQ, one_mul]

theorem change_one (ρ : R →+* S) {Q : Series R} (hQ : constantCoeff Q = 1) :
    constantCoeff (change ρ Q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, change, coeff_map, coeff_zero_eq_constantCoeff_apply, hQ, map_one]

theorem map_ghost (ρ : R →+* S) {Q : Series R} (hQ : constantCoeff Q = 1) (n : ℕ) :
    ρ (ghost Q n) = ghost (change ρ Q) n := by
  have h : change ρ (logarithmic Q) = logarithmic (change ρ Q) := by
    apply (isUnit_iff_constantCoeff.mpr ((change_one ρ hQ).symm ▸ isUnit_one) :
      IsUnit (change ρ Q)).mul_right_cancel
    rw [← map_mul, ← dlog hQ, ← dlog (change_one ρ hQ)]
    ext k
    simp [change, coeff_derivative]
  rw [ghost, ghost, ← h, change, coeff_map, AddMonoidAlgebra.coeff_mapRingHom]

def Solves (Q : Series R) (A : PowerSeries R) : Prop :=
  constantCoeff A = 1 ∧ ∀ n : ℕ, (↑(n+1 : ℕ) : R) * coeff (n+1) A =
    ∑ k ∈ Finset.range (n+1), ghost Q k * coeff (n-k) A

theorem Solves.map {Q : Series R} {A : PowerSeries R} (h : Solves Q A)
    (hQ : constantCoeff Q = 1) (ρ : R →+* S) :
    Solves (change ρ Q) (PowerSeries.map ρ A) := by
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h.1, map_one], fun n => ?_⟩
  simpa only [coeff_map, map_mul, map_natCast, map_sum, map_ghost ρ hQ] using congrArg ρ (h.2 n)

theorem Solves.unique [IsDomain R] [CharZero R] {Q : Series R} {A B : PowerSeries R}
    (h : Solves Q A) (g : Solves Q B) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h.1, g.1]
    | succ n =>
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : (↑(n+1 : ℕ) : R) ≠ 0)
      rw [h.2, g.2]
      exact Finset.sum_congr rfl (fun i _ => by rw [ih (n-i) (by omega)])

abbrev Poly (R : Type*) := MvPolynomial R ℤ
open scoped Classical in
def liftScalar (r : R) : Poly R := if r = 0 then 0 else MvPolynomial.X r

@[simp] theorem lift_zero : liftScalar (0 : R) = 0 := by simp [liftScalar]

def liftSeries (Q : Series R) : Series (Poly R) :=
  mk fun n => if n = 0 then 1 else
    AddMonoidAlgebra.ofCoeff ((coeff n Q).coeff.mapRange liftScalar lift_zero)

@[simp] theorem lift_one (Q : Series R) : constantCoeff (liftSeries Q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, liftSeries, coeff_mk, ite_eq_left rfl]

def spec (R : Type*) [CommRing R] : Poly R →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) id
def subst (ρ : R →+* S) : Poly R →+* Poly S :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Poly S)) (fun r => liftScalar (ρ r))

theorem spec_lift (r : R) : spec R (liftScalar r) = r := by
  unfold liftScalar
  split <;> simp_all [spec]

theorem subst_lift (ρ : R →+* S) (r : R) :
    subst ρ (liftScalar r) = liftScalar (ρ r) := by
  by_cases h : r = 0
  · simp [h]
  rw [liftScalar, ite_eq_right h, subst, MvPolynomial.eval₂Hom_X']

theorem eval_lift {Q : Series R} (hQ : constantCoeff Q = 1) :
    change (spec R) (liftSeries Q) = Q := by
  ext n p
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, change_one (spec R) (lift_one Q),
      coeff_zero_eq_constantCoeff_apply, hQ]
  | succ n => simp [change, liftSeries, AddMonoidAlgebra.coeff_mapRingHom, spec_lift]

theorem map_lift (ρ : R →+* S) (Q : Series R) :
    change (subst ρ) (liftSeries Q) = liftSeries (change ρ Q) := by
  ext n p
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, change_one (subst ρ) (lift_one Q),
      coeff_zero_eq_constantCoeff_apply, lift_one]
  | succ n => simp [change, liftSeries, AddMonoidAlgebra.coeff_mapRingHom, subst_lift]

def polySeries (Q : Series R) : PowerSeries (Poly R) :=
  mk (Turns.Unit.exists_projected _ _ (lift_one Q) (dlog (lift_one Q))).choose

theorem poly_solves (Q : Series R) : Solves (liftSeries Q) (polySeries Q) := by
  have h := (Turns.Unit.exists_projected _ _ (lift_one Q) (dlog (lift_one Q))).choose_spec
  refine ⟨?_, fun n => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, polySeries, coeff_mk, h.1]
  simpa only [polySeries, coeff_mk, ghost] using h.2 n

def normSeries (Q : Series R) : PowerSeries R :=
  PowerSeries.map (spec R) (polySeries Q)

theorem solves {Q : Series R} (hQ : constantCoeff Q = 1) : Solves Q (normSeries Q) := by
  have h := (poly_solves Q).map (lift_one Q) (spec R)
  rwa [eval_lift hQ] at h

theorem normSeries_constant (Q : Series R) : constantCoeff (normSeries Q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, normSeries, coeff_map,
    coeff_zero_eq_constantCoeff_apply, (poly_solves Q).1, map_one]

theorem map_normSeries (ρ : R →+* S) (Q : Series R) :
    PowerSeries.map ρ (normSeries Q) = normSeries (change ρ Q) := by
  have h := (poly_solves Q).map (lift_one Q) (subst ρ)
  rw [map_lift] at h
  have e := h.unique (poly_solves _)
  have he : ρ.comp (spec R) = (spec S).comp (subst ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro i
      simp
    · intro i
      simp only [RingHom.comp_apply, subst, MvPolynomial.eval₂Hom_X', spec_lift]
      simp [spec]
  rw [normSeries, normSeries, ← e]
  ext n
  simp only [coeff_map]
  exact DFunLike.congr_fun he _

theorem normSeries_rec {Q : Series R} (hQ : constantCoeff Q = 1) (n : ℕ) :
    (↑(n+1 : ℕ) : R) * coeff (n+1) (normSeries Q) = ∑ k ∈ Finset.range (n+1),
      (coeff (k+1) (invOfUnit Q 1 * (X * derivative Q))).coeff 0 * coeff (n-k) (normSeries Q) := by
  simpa only [mul_left_comm (invOfUnit Q 1) X, coeff_succ_X_mul, ghost, logarithmic]
    using (solves hQ).2 n

end Turns.LaurentNorm
