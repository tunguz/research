import Turns.ReversalStraightLimitParity
import Turns.ReversalStraightSigned

/-! # Signed top determinant in the squared bond variable -/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open PowerSeries LaurentNorm
variable {A : Type*} [CommRing A] {r D E c : A}

theorem signed_six :
    signed r D E c = 6 * dividedEuler r D E c := by
  have h := topNorm_spec r D E c
  exact h.signed_eq.symm.trans h.all_orders

private theorem dividedEuler_odd_lift [IsDomain A] [CharZero A]
    {n : ℕ} (hn : ¬2 ∣ n) : coeff n (dividedEuler r D E c) = 0 := by
  have h := topNorm_spec r D E c
  let N := topNorm r D E c
  have hs : rescale (-1 : A) N = N := by
    ext j
    rw [coeff_rescale]
    by_cases hj : 2 ∣ j
    · obtain ⟨k,rfl⟩ := hj
      rw [pow_mul]; norm_num
    rw [show coeff j N = 0 from h.odd hj,mul_zero]
  have he : rescale (-1 : A) (euler N) = euler N := by
    apply (isUnit_iff_constantCoeff.mpr (h.constant.symm ▸ isUnit_one) : IsUnit N).mul_right_cancel
    conv_lhs => arg 2; rw [← hs]
    rw [← map_mul,euler_product h.constant]
    have hv : rescale (-1 : A) (X * derivative N) =
        X * derivative (rescale (-1 : A) N) := by
      ext k
      simp only [coeff_rescale, Ising3D.coeff_X_mul_derivative, mul_left_comm]
    rw [hv,hs]
  have hm := congrArg (coeff n) he
  rw [coeff_rescale,(Nat.odd_iff.mpr (by omega : n%2 = 1)).neg_one_pow,neg_one_mul,
    show euler N = _ from h.all_orders,coeff_num'] at hm
  apply mul_left_cancel₀ (by norm_num : (12 : A) ≠ 0)
  linear_combination -hm

theorem dividedEuler_odd {n : ℕ} (hn : ¬2 ∣ n) :
    coeff n (dividedEuler r D E c) = 0 := by
  have he := dividedEuler_odd_lift (r := liftScalar r) (D := liftScalar D)
    (E := liftScalar E) (c := liftScalar c) hn
  have hm := congrArg (spec A) he
  rwa [← coeff_map,dividedEuler_map,spec_lift,spec_lift,spec_lift,spec_lift,map_zero] at hm

/-- The coefficient law uses no division at all, even in positive characteristic. -/
theorem polynomial_divided :
    dividedEuler (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) =
      expand 2 (by decide) (mk (dividedPoly r D c)) := by
  ext n
  by_cases hn : 2 ∣ n
  · obtain ⟨k,rfl⟩ := hn
    rw [coeff_expand_mul,coeff_mk]
    rfl
  rw [coeff_expand_of_not_dvd _ _ _ hn,dividedEuler_odd hn]

theorem polynomial_signed_iff [IsDomain A] [CharZero A] {F : ℕ → Polynomial A} :
    6 * expand 2 (by decide) (mk F) =
      signed (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) ↔
      ∀ n, F n = dividedPoly r D c n := by
  rw [signed_six,polynomial_divided]
  constructor
  · intro h n
    have he := congrArg (coeff (2*n)) h
    rw [coeff_num',coeff_num',coeff_expand_mul,coeff_expand_mul,coeff_mk,coeff_mk] at he
    exact mul_left_cancel₀ (by norm_num : (6 : Polynomial A) ≠ 0) he
  · intro h; rw [funext h]

end Turns.Reversal.Straight.Boundary
