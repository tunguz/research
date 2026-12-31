import Turns.ReversalDecayMomentPoly

/-!
# Actual phase extraction for the one-axis formulas

All products are formal in t. Each t-degree contains a finite
antidiagonal, and the single phase coefficient is read there.
The phase can be in ℤ or in the walk displacement group ℤ³.
-/

noncomputable section
namespace Turns.Decay.Moment

open PowerSeries Finset

variable (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G]

/-- Linear ray factor 1 - t z^u. -/
def ray (u : G) : (AddMonoidAlgebra R G)⟦X⟧ :=
  1 - C (AddMonoidAlgebra.single u 1) * X

/-- The inverse of the (a+1)-st power of the ray factor. -/
def rayInverse (u : G) (a : ℕ) : (AddMonoidAlgebra R G)⟦X⟧ :=
  rescale (AddMonoidAlgebra.single u 1) (mk fun n ↦ ((a+n).choose a : AddMonoidAlgebra R G))

theorem rayInverse_mul (u : G) (a : ℕ) :
    rayInverse R u a * ray R u ^ (a+1) = 1 := by
  have h := congrArg (rescale (AddMonoidAlgebra.single u (1 : R)))
    (mk_add_choose_mul_one_sub_pow_eq_one (AddMonoidAlgebra R G) a)
  simpa only [ray, rayInverse, map_mul, map_pow, map_sub, map_one, rescale_X] using h

theorem coeff_rayInverse (u : G) (a n : ℕ) :
    coeff n (rayInverse R u a) = AddMonoidAlgebra.single (n • u) ((a+n).choose a : R) := by
  rw [rayInverse, coeff_rescale, coeff_mk, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single, add_zero, one_pow, one_mul]

/-- Keep the zero phase independently in every t-degree. -/
def ct (p : (AddMonoidAlgebra R G)⟦X⟧) : R⟦X⟧ :=
  mk (fun n ↦ (coeff n p).coeff 0)

theorem ct_rayInverses (u : G) (hu : Function.Injective (fun n : ℕ ↦ n • u)) (a b : ℕ) :
    ct R (rayInverse R u a * rayInverse R (-u) b) = PowerSeries.expand 2 two_ne_zero (diagonal R a b) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [ct, coeff_mk, coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_rayInverse, AddMonoidAlgebra.single_mul_single, neg_nsmul,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ← sub_eq_add_neg, sub_eq_zero, hu.eq_iff]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [coeff_expand_mul, diagonal, coeff_mk,
      sum_eq_single_of_mem (k,k) (by rw [mem_antidiagonal, two_mul])]
    · simp
    · rintro ⟨i,j⟩ hij hne
      rw [mem_antidiagonal] at hij
      simp only [Prod.mk.injEq, ne_eq] at hne
      simp only at hij ⊢
      exact ite_eq_right (by omega : i ≠ j)
  · rw [coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega : ¬2 ∣ 2*k+1)]
    refine sum_eq_zero ?_
    rintro ⟨i,j⟩ hij
    rw [mem_antidiagonal] at hij
    simp only at hij ⊢
    exact ite_eq_right (by omega : i ≠ j)

def D (u : G) := ray R u * ray R (-u)

/-- Exact numerator and denominator for CT D^{-j}, where j=m+1 and t²=X. -/
theorem ct_inverse_D (u : G) (hu : Function.Injective (fun n : ℕ ↦ n • u)) (m : ℕ) :
    (1-X^2)^(2*m+1) * ct R (invOfUnit (D R u) 1 ^ (m+1)) =
      PowerSeries.expand 2 two_ne_zero (↑(numerator_polynomial R m) : R⟦X⟧) := by
  have hc : constantCoeff (D R u) = ↑(1 : (AddMonoidAlgebra R G)ˣ) := by simp [D, ray]
  have hv : invOfUnit (D R u) 1 ^ (m+1) = rayInverse R u m * rayInverse R (-u) m := by
    have hunit : IsUnit (D R u ^ (m+1)) :=
      (isUnit_iff_constantCoeff.mpr (by rw [hc]; exact Units.isUnit _)).pow _
    apply hunit.mul_left_cancel
    rw [← mul_pow, mul_invOfUnit _ _ hc, one_pow, D, mul_pow]
    rw [mul_mul_mul_comm, mul_comm _ (rayInverse R u _), rayInverse_mul,
      mul_comm _ (rayInverse R (-u) _), rayInverse_mul, one_mul]
  rw [hv, ct_rayInverses R u hu, ← squared_diagonal_polynomial, map_mul, map_pow,
    map_sub, map_one, expand_X]
  simp only [diagonal, sq, Nat.add_comm m]

theorem step_injective (r : Walk.Ray) : Function.Injective (fun n : ℕ ↦ n • Walk.step r) := by
  intro i j h
  have e := congrFun h r.1
  cases hr : r.2 <;> simp [Walk.step, hr] at e <;> exact e

theorem ct_inverse_walk (r : Walk.Ray) (m : ℕ) :
    (1-X^2)^(2*m+1) * ct R (invOfUnit (D R (Walk.step r)) 1 ^ (m+1)) =
      PowerSeries.expand 2 two_ne_zero (↑(numerator_polynomial R m) : R⟦X⟧) :=
  ct_inverse_D R (Walk.step r) (step_injective r) m

end Turns.Decay.Moment

