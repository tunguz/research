import Turns.ReversalMomentCone
import Turns.ReversalProjectionMoments
import Turns.ReversalMomentAxisSingle
import Turns.ReversalDecayMomentCT

/-!
# Laurent projection in the local variable τ = 1−X

The constant phase coefficient of Dʲ is a polynomial for nonnegative j.
For j=−(m+1), it has the same numerator as the positive m case, divided
by τ^(2m+1). All identities are valid over arbitrary commutative rings.
-/
noncomputable section
namespace Turns.ReversalMoment
open Reversal.ProjectionMoments PowerSeries
open scoped Polynomial LaurentPolynomial
open LaurentPolynomial (T)

variable {R S : Type*} [CommRing R] [CommRing S]

def axisLaurent (R : Type*) [CommRing R] : ℤ → R[T;T⁻¹]
  | .ofNat n => (reflected R n).toLaurent
  | .negSucc n => T (-↑(2*n+1 : ℕ)) * (reflected R n).toLaurent

theorem axisLaurent_nonneg (R : Type*) [CommRing R] (m : ℕ) :
    axisLaurent R (m : ℤ) = (reflected R m).toLaurent := rfl

theorem axisLaurent_neg (R : Type*) [CommRing R] (m : ℕ) :
    axisLaurent R (-↑(m+1 : ℕ)) = T (-↑(2*m+1 : ℕ)) * (reflected R m).toLaurent := rfl

theorem expand_reflected (R : Type*) [CommRing R] (m : ℕ) :
    Decay.expand (reflected R m).toLaurent = num m (X : R⟦X⟧) := by
  rw [Decay.expand_toLaurent, reflected, Decay.reflect_twice, Decay.Moment.numerator_polynomial,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [num, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  simp only [map_pow, map_natCast]

theorem expand_T_nat (R : Type*) [CommRing R] (m : ℕ) :
    Decay.expand (T (m:ℤ)) = (1-X : R⟦X⟧)^m := by
  have h : Decay.expand (T 1) = (1-X : R⟦X⟧) := by
    rw [← Polynomial.toLaurent_X, Decay.expand_toLaurent, Polynomial.X_comp]
    simp
  rw [← h, ← map_pow, LaurentPolynomial.T_pow, mul_one]

/-- Expansion in X is the series of the even phase coefficients in t. -/
theorem expand_axisLaurent (R : Type*) [CommRing R] (j : ℤ) :
    Decay.expand (axisLaurent R j) = omegaSeries R j := by
  cases j with
  | ofNat m =>
    change Decay.expand (axisLaurent R ↑m) = omegaSeries R ↑m
    rw [axisLaurent_nonneg, expand_reflected, omega_nonneg_num]
  | negSucc m =>
    change Decay.expand (axisLaurent R (-↑(m+1 : ℕ))) = omegaSeries R (-↑(m+1 : ℕ))
    have h : IsUnit (1-X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
    apply (h.pow (2*m+1)).mul_left_cancel
    rw [omega_neg_num, axisLaurent_neg, ← expand_T_nat, ← map_mul, ← mul_assoc,
      ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul,
      expand_reflected]

theorem expanded_axis_ct (R : Type*) [CommRing R] (j : ℤ) :
    PowerSeries.expand 2 two_ne_zero (Decay.expand (axisLaurent R j)) =
      Decay.Moment.ct R (symPhase R j) := by
  apply PowerSeries.ext
  intro n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [expand_axisLaurent, coeff_expand_mul, omegaSeries, coeff_mk, Decay.Moment.ct, coeff_mk]
    rfl
  · rw [coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega : ¬ 2 ∣ 2*m+1),
      Decay.Moment.ct, coeff_mk]
    exact (omega_odd (R := R) j m).symm

theorem map_axisLaurent (f : R →+* S) (j : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (axisLaurent R j) = axisLaurent S j := by
  apply Decay.expand_injective
  rw [Decay.expand_map, expand_axisLaurent, expand_axisLaurent]
  ext n
  rw [coeff_map, omega_coeff, omega_coeff, map_pow, map_intCast]

theorem clear_axisLaurent (R : Type*) [CommRing R] (n : ℕ) :
    (T (↑(2*n+1 : ℕ)) * axisLaurent R (-↑(n+1 : ℕ))) =
      (reflected R n).toLaurent := by
  rw [axisLaurent_neg, ← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, one_mul]

/-- Lowest possible exponent of the constant phase coefficient of D^j. -/
def axisOrder (j : ℤ) : ℤ := if j < 0 then 2*j+1 else 0

theorem axis_regular (R : Type*) [CommRing R] (j : ℤ) :
    ∃ P : R[X], axisLaurent R j = T (axisOrder j) * P.toLaurent := by
  cases j with
  | ofNat n =>
    refine ⟨reflected R n, ?_⟩
    rw [axisOrder, ite_eq_right (show ¬Int.ofNat n < 0 from not_lt_of_ge (Int.natCast_nonneg n)), LaurentPolynomial.T_zero, one_mul]
    rfl
  | negSucc n =>
    refine ⟨reflected R n, ?_⟩
    rw [axisOrder, ite_eq_left (by omega), show 2*Int.negSucc n+1 = -↑(2*n+1 : ℕ) by omega]
    rfl

theorem laurent_coeff_zero (P : R[X]) {j : ℤ} (hj : j < 0) :
    P.toLaurent.coeff j = 0 := by
  rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map]
  rintro ⟨n, _, rfl⟩
  exact hj.not_ge (Int.natCast_nonneg n)

theorem shifted_coeff_zero (P : R[X]) {k j : ℤ} (hj : j < k) :
    (T k * P.toLaurent).coeff j = 0 := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    laurent_coeff_zero _ (by omega)]

theorem axis_zero {i j : ℤ} (h : i < axisOrder j) :
    (axisLaurent R j).coeff i = 0 := by
  obtain ⟨P,hP⟩ := axis_regular R j
  rw [hP, shifted_coeff_zero P h]

end Turns.ReversalMoment

namespace Turns.ReversalMoment.Cone
open LaurentPolynomial (T)
open scoped Polynomial LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- Discard the parameter-weight marker and project the three independent
phase variables in each Laurent monomial. -/
def project : Ph R →+ R[T;T⁻¹] :=
  AddMonoidAlgebra.liftNC LaurentPolynomial.C.toAddMonoidHom fun x =>
    let i := x.toAdd
    T i.2.1 * axisLaurent R i.2.2.1 * axisLaurent R i.2.2.2.1 * axisLaurent R i.2.2.2.2

theorem project_single (i : Ix) (a : R) :
    project (AddMonoidAlgebra.single i a) = LaurentPolynomial.C a *
      (T i.2.1 * axisLaurent R i.2.2.1 * axisLaurent R i.2.2.2.1 * axisLaurent R i.2.2.2.2) := by
  rw [project, AddMonoidAlgebra.liftNC_single]
  rfl

theorem project_single_regular (i : Ix) (a : R) :
    ∃ P : R[X], project (AddMonoidAlgebra.single i a) =
      T (i.2.1 + axisOrder i.2.2.1 + axisOrder i.2.2.2.1 + axisOrder i.2.2.2.2) * P.toLaurent := by
  obtain ⟨u,hu⟩ := axis_regular R i.2.2.1
  obtain ⟨v,hv⟩ := axis_regular R i.2.2.2.1
  obtain ⟨w,hw⟩ := axis_regular R i.2.2.2.2
  refine ⟨Polynomial.C a * u * v * w, ?_⟩
  rw [project_single, hu, hv, hw, LaurentPolynomial.T_add, LaurentPolynomial.T_add,
    LaurentPolynomial.T_add, map_mul, map_mul, map_mul, Polynomial.toLaurent_C]
  ring

theorem project_single_zero (i : Ix) (a : R) {k : ℤ}
    (hk : k < i.2.1 + axisOrder i.2.2.1 + axisOrder i.2.2.2.1 + axisOrder i.2.2.2.2) :
    (project (AddMonoidAlgebra.single i a)).coeff k = 0 := by
  obtain ⟨P,hP⟩ := project_single_regular i a
  rw [hP, shifted_coeff_zero P hk]

end Turns.ReversalMoment.Cone
