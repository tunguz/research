import Magnetization.MarkedConvolution
import Magnetization.MarkedTorus

/-!
# Truncated division in the finite prescription

Given integer tables of coefficients `q` and `r` for the graph polynomial
and the marked numerator, the algorithm uses only the entries in the
rectangle `[0,n] × [0,k]`. No division of power series is required to evaluate
the recursion.
-/

open IsingGalois Polynomial
open scoped PowerSeries

namespace Magnetization

/-- Triangular division by the activity polynomial with constant term one.
The recursion in `j` uses only temperature indices ≤ `k`. -/
def activityDivision (q r : ℕ → ℕ → ℤ) (j k : ℕ) : ℤ :=
  r j k - ∑ i : Fin j, ∑ l ∈ Finset.range (k+1),
    activityDivision q r i.val l * q (j-i.val) (k-l)
termination_by j
decreasing_by exact i.isLt

/-- The finite integer formula given the unmarked and marked graph tables. -/
def finiteCoefficient (q r : ℕ → ℕ → ℤ) (n k : ℕ) : ℤ :=
  ((n.centralBinom / 2 : ℕ) : ℤ) * ((n+k-1).choose k : ℤ) -
    ∑ l ∈ Finset.range (k+1), ((n+l-1).choose l : ℤ) *
      ∑ j ∈ Finset.Icc 1 n, ((2*n).choose (n+j) : ℤ) * activityDivision q r j (k-l)

/-- The algorithm consults only coefficients through the requested degree
in each variable. -/
theorem finiteCoefficient_congr {q r q' r' : ℕ → ℕ → ℤ} {n k : ℕ}
    (hq : ∀ j ≤ n, ∀ l ≤ k, q j l = q' j l) (hr : ∀ j ≤ n, ∀ l ≤ k, r j l = r' j l) :
    finiteCoefficient q r n k = finiteCoefficient q' r' n k := by
  have h : ∀ j ≤ n, ∀ l ≤ k, activityDivision q r j l = activityDivision q' r' j l := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj l hl
      rw [activityDivision.eq_1 q r j l, activityDivision.eq_1 q' r' j l, hr j hj l hl]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
      have hit := i.isLt
      have ht' := Finset.mem_range.mp ht
      rw [ih i hit (by omega) t (by omega), hq _ (by omega) _ (by omega)]
  unfold finiteCoefficient
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h j (Finset.mem_Icc.mp hj).2 _ (Nat.sub_le _ _)]

theorem activityDivision_eq (L : ℕ) [NeZero L] (o : Torus L) (j k : ℕ) :
    activityDivision (graphTable (QV L)) (graphTable (markedQ (torusGraph L) o)) j k =
      (PowerSeries.coeff j (markedSeries L o)).coeff k := by
  induction j using Nat.strong_induction_on generalizing k with
  | ind j ih =>
    have h := congrArg (PowerSeries.coeff j) (markedSeries_mul_QV L o)
    have hc : (QV L).coeff 0 = 1 := Certificate.Outer.Qpoly_coeff_zero _
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_coe] at h
    simp only [coeff_coe, Nat.sub_self, hc, mul_one] at h
    rw [← Fin.sum_univ_eq_sum_range] at h
    rw [activityDivision, graphTable, ← h, coeff_add,
      finsetSum_coeff, sub_eq_iff_eq_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ih i i.isLt, graphTable]

theorem finiteCoefficient_eq (L : ℕ) [NeZero L] (o : Torus L)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    finiteCoefficient (graphTable (QV L)) (graphTable (markedQ (torusGraph L) o)) n k =
      unmarked n k - jointCoeff n k (markedSeries L o) := by
  rw [finiteCoefficient, unmarked, jointCoeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    activityCoeff_eq_sum _ _ (marked_zero L o)]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn,
    PowerSeries.coeff_mk, Nat.choose_symm_add, show n - 1 + l = n + l - 1 by omega,
    coeff_coe, finsetSum_coeff]
  simp only [activityDivision_eq, coeff_natCast_mul]

end Magnetization
