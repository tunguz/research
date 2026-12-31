import Turns.ReversalRepeatDegreeBase
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Constant terms under interchange of a factor and its inverse

The square of the inverse-binomial sequence has a rational generating
function. We prove the identity over every commutative ring using
Vandermonde twice. The degree bound uses no division in that ring.
-/

noncomputable section
namespace Turns.RepeatDegree

open PowerSeries Axis Finset

private theorem vandermonde (m n : ℕ) :
    (m+n).choose m = ∑ r ∈ range (m+1), m.choose r * n.choose r := by
  rw [add_comm m n, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro r hr
  rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hr)), mul_comm]

variable {R : Type*} [CommRing R]

/-- The polynomial with squared binomial coefficients. -/
def num (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  mk fun j => (m.choose j : R) ^ 2

def sqSeq (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  mk fun j => ((m+j).choose m : R) ^ 2

theorem num_eq (m : ℕ) :
    num R m = ∑ j ∈ range (m+1), C ((m.choose j : R)^2) * X ^ j := by
  ext1 n
  rw [num, coeff_mk, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; simp

theorem sqSeq_eq (m : ℕ) :
    sqSeq R m = ∑ j ∈ range (m+1),
      C ((m.choose j : R) * (m+j).choose m) * (X ^ j * PowerSeries.mk 1 ^ (m+j+1)) := by
  ext1 n
  rw [sqSeq, coeff_mk, sq]
  conv_lhs => lhs; rw [vandermonde, Nat.cast_sum]
  rw [sum_mul, map_sum]
  apply sum_congr rfl
  intro j _
  rw [coeff_C_mul, coeff_X_pow_mul', mk_one_pow_eq_mk_choose_add, coeff_mk]
  by_cases h : j ≤ n
  · rw [ite_eq_left h, show m+j+(n-j) = m+n by omega]
    have hs := Nat.choose_mul (n := m+n) (k := m+j) (s := m) (by omega)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hs
    rw [Nat.cast_mul, mul_assoc, mul_comm (n.choose j : R), ← Nat.cast_mul, ← hs, Nat.cast_mul]
    ring
  · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    simp

/-- A binomial average of the falling-binomial coefficients. -/
private theorem bernstein (x : R) (m j : ℕ) (hj : j ≤ m) :
    (∑ r ∈ range (m+1), (m.choose r : R) * (r.choose j : R) * (x^r * (1-x)^(m-r))) =
      (m.choose j : R) * x^j := by
  rw [← sum_range_add_sum_Ico _ (by omega : j ≤ m+1)]
  have hz : (∑ r ∈ range j, (m.choose r : R) * (r.choose j : R) *
      (x^r * (1-x)^(m-r))) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hr)]
    simp
  rw [hz, zero_add, sum_Ico_eq_sum_range]
  have h : (∑ d ∈ range (m-j+1), x^d * (1-x)^(m-j-d) * ((m-j).choose d : R)) = 1 := by
    rw [← add_pow, add_sub_cancel, one_pow]
  conv_rhs => rw [← mul_one ((m.choose j : R) * x^j), ← h, mul_sum]
  rw [show m+1-j = m-j+1 by omega]
  refine sum_congr rfl fun d hd => ?_
  rw [← Nat.cast_mul, Nat.choose_mul (by omega : j ≤ j+d), Nat.add_sub_cancel_left,
    Nat.cast_mul, pow_add, show m-(j+d) = m-j-d by omega]
  ring

private theorem numerators (x : R) (m : ℕ) :
    (∑ r ∈ range (m+1), ((m.choose r : R) * (m+r).choose m) * (x^r * (1-x)^(m-r))) =
    ∑ j ∈ range (m+1), (m.choose j : R)^2 * x^j := by
  simp only [vandermonde, Nat.cast_sum, Nat.cast_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h := bernstein x m j (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [sq, mul_assoc, ← h, mul_sum]
  apply sum_congr rfl
  intro r _
  ring

theorem sqSeq_mul (m : ℕ) :
    sqSeq R m * (1-X)^(2*m+1) = num R m := by
  have he (j : ℕ) (hj : j ≤ m) :
      (mk 1 : R⟦X⟧)^(m+j+1) * (1-X)^(2*m+1) = (1-X)^(m-j) := by
    rw [show 2*m+1 = (m+j+1)+(m-j) by omega, pow_add (1-X), ← mul_assoc, ← mul_pow,
      mk_one_mul_one_sub_eq_one, one_pow, one_mul]
  rw [sqSeq_eq, sum_mul, num_eq]
  have hn := numerators (X : R⟦X⟧) m
  simp only [map_pow, map_mul, map_natCast]
  rw [← hn]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_assoc, mul_assoc (X^j), he j (Nat.le_of_lt_succ (mem_range.mp hj))]


theorem coeff_one_sub_X_pow (m j : ℕ) :
    coeff j ((1-X)^m : R⟦X⟧) = (-1)^j * (m.choose j : R) := by
  have h : coeff j ((1+X)^m : R⟦X⟧) = (m.choose j : R) := by
    simpa only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
      using (Polynomial.coeff_coe ((1 + Polynomial.X : Polynomial R)^m) j).trans
        (Polynomial.coeff_one_add_X_pow R m j)
  rw [← h, ← coeff_rescale, map_pow (rescale (-1 : R)), map_add, map_one, rescale_X, map_neg, map_one, neg_mul,
    one_mul, ← sub_eq_add_neg]

theorem ct_Y_pow (m : ℕ) :
    projectAxis ((Y : AxisSeries R)^m) = expand 2 (by decide) (num R m) := by
  ext1 n
  rw [projectAxis, coeff_mk, Y, mul_pow, ← map_pow, ← map_pow]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ctCoeff_even_rays, coeff_one_sub_X_pow, coeff_expand_mul, num, coeff_mk,
      ← sq, mul_pow, ← pow_mul, mul_comm j, pow_mul, neg_sq, one_pow, one_pow, one_mul]
  · rw [ctCoeff_odd_rays, coeff_expand_of_not_dvd _ _ _ (by omega)]

theorem ct_Yinv_pow (m : ℕ) :
    projectAxis ((Yinv : AxisSeries R)^(m+1)) = expand 2 (by decide) (sqSeq R m) := by
  ext1 n
  rw [projectAxis, coeff_mk, Yinv, mul_pow, ← map_pow, ← map_pow]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ctCoeff_even_rays, mk_one_pow_eq_mk_choose_add, coeff_expand_mul, sqSeq,
      coeff_mk, coeff_mk, sq]
  · rw [ctCoeff_odd_rays, coeff_expand_of_not_dvd _ _ _ (by omega)]

def G : AxisSeries R := Yinv * (1-X^2)^2

theorem Y_mul_G : (Y * G : AxisSeries R) = (1-X^2)^2 := by
  rw [G, ← mul_assoc, Y_mul_Yinv, one_mul]

theorem ct_G_pow (m : ℕ) :
    projectAxis ((G : AxisSeries R)^(m+1)) = projectAxis (Y^m) * (1-X^2) := by
  have hp : (((1-X^2)^2)^(m+1) : AxisSeries R) =
      PowerSeries.map LaurentPolynomial.C (((1-X^2)^2)^(m+1) : R⟦X⟧) := by
    simp only [map_pow, map_sub, map_one, map_X]
  rw [G, mul_pow, hp, projectAxis_mul, ct_Yinv_pow, ct_Y_pow, ← pow_mul,
    show 2*(m+1) = (2*m+1)+1 by omega, pow_succ, ← mul_assoc]
  have h := congrArg (expand 2 (by decide)) (sqSeq_mul (R := R) m)
  rw [map_mul, map_pow, map_sub, map_one, expand_X] at h
  rw [h]

end Turns.RepeatDegree
