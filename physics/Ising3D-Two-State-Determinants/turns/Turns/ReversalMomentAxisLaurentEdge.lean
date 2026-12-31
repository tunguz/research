import Turns.ReversalMomentAxisLaurent
import Turns.ReversalMomentQuot

/-!
# Two boundary coefficients of a complete three-axis Laurent projection

For a nonnegative power j the reflected numerator uses m=j. For j<0 it
uses m=−1−j. Its value at zero is the central binomial coefficient of m,
and twice its derivative is −m times that value. Products keep this
identity with the sum of the three m values.
-/

noncomputable section
namespace Turns.ReversalMoment
open scoped LaurentPolynomial Polynomial
open LaurentPolynomial (T)

def axisRank (j : ℤ) : ℕ := if j < 0 then (-1-j).toNat else j.toNat

theorem axisLaurent_eq (R : Type*) [CommRing R] (j : ℤ) :
    axisLaurent R j = T (axisOrder j) * (reflected R (axisRank j)).toLaurent := by
  cases j with
  | ofNat n =>
    have h : ¬ Int.ofNat n < 0 := not_lt_of_ge (Int.natCast_nonneg n)
    rw [axisRank, axisOrder, ite_eq_right h, ite_eq_right h, LaurentPolynomial.T_zero, one_mul]
    rfl
  | negSucc n =>
    have h : Int.negSucc n < 0 := by omega
    rw [axisRank, axisOrder, ite_eq_left h, ite_eq_left h, show (-1-Int.negSucc n).toNat = n by omega,
      show 2*Int.negSucc n+1 = -↑(2*n+1 : ℕ) by omega]
    rfl

variable {R : Type*} [CommRing R]

theorem shifted_coeff (P : R[X]) (k : ℤ) (n : ℕ) :
    (T k * P.toLaurent).coeff (k+n) = P.coeff n := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    neg_add_cancel_left, LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding (R := ℤ)).injective _ n

namespace Cone

def order (i : Ix) : ℤ :=
  i.2.1 + axisOrder i.2.2.1 + axisOrder i.2.2.2.1 + axisOrder i.2.2.2.2

def reflectedProd (R : Type*) [CommRing R] (i : Ix) : R[X] :=
  reflected R (axisRank i.2.2.1) * reflected R (axisRank i.2.2.2.1) *
    reflected R (axisRank i.2.2.2.2)

def lead (R : Type*) [CommRing R] (i : Ix) : R :=
  (Nat.centralBinom (axisRank i.2.2.1) : R) *
    (Nat.centralBinom (axisRank i.2.2.2.1) : R) *
    (Nat.centralBinom (axisRank i.2.2.2.2) : R)

def rank (i : Ix) : ℕ :=
  axisRank i.2.2.1 + axisRank i.2.2.2.1 + axisRank i.2.2.2.2

theorem project_single_at (i : Ix) (a : R) (n : ℕ) :
    (project (AddMonoidAlgebra.single i a)).coeff (order i+n) =
      a * (reflectedProd R i).coeff n := by
  rw [← Polynomial.coeff_C_mul, ← shifted_coeff _ (order i), project_single, order,
    axisLaurent_eq, axisLaurent_eq, axisLaurent_eq, reflectedProd,
    LaurentPolynomial.T_add, LaurentPolynomial.T_add, LaurentPolynomial.T_add,
    map_mul, map_mul, map_mul, Polynomial.toLaurent_C]
  congr 1
  ac_rfl

private theorem prod_zero (P Q : R[X]) :
    (P*Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

theorem project_single_head (i : Ix) (a : R) :
    (project (AddMonoidAlgebra.single i a)).coeff (order i) = a * lead R i := by
  have h := project_single_at i a 0
  simpa only [Nat.cast_zero, add_zero, reflectedProd, prod_zero,
    reflected_constant, lead] using h

private theorem prod_next (P Q : R[X]) :
    (P*Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem project_single_next (i : Ix) (a : R) :
    2 * (project (AddMonoidAlgebra.single i a)).coeff (order i+1) =
      -(rank i : R) * (a * lead R i) := by
  have h := project_single_at i a 1
  rw [Nat.cast_one] at h
  rw [h, reflectedProd, prod_next, prod_next, prod_zero]
  simp only [reflected_constant, lead, rank, Nat.cast_add]
  linear_combination
      a * (Nat.centralBinom (axisRank i.2.2.2.1) : R) * (Nat.centralBinom (axisRank i.2.2.2.2) : R) * reflected_linear R (axisRank i.2.2.1) +
      a * (Nat.centralBinom (axisRank i.2.2.1) : R) * (Nat.centralBinom (axisRank i.2.2.2.2) : R) * reflected_linear R (axisRank i.2.2.2.1) +
      a * (Nat.centralBinom (axisRank i.2.2.1) : R) * (Nat.centralBinom (axisRank i.2.2.2.1) : R) * reflected_linear R (axisRank i.2.2.2.2)

def count (i : Ix) : ℤ :=
  (if i.2.2.1 < 0 then 1 else 0) + (if i.2.2.2.1 < 0 then 1 else 0) +
    (if i.2.2.2.2 < 0 then 1 else 0)

theorem order_cost (i : Ix) : order i = i.2.1 - 2*(cost i : ℤ) + count i := by
  simp only [order, axisOrder, cost, count, Nat.cast_add]
  split_ifs <;> omega

theorem Safe.lower {i : Ix} (hi : Safe i) : count i - i.1 ≤ order i := by
  rw [order_cost]
  unfold Safe at hi
  omega

theorem Safe.nonempty {i : Ix} (hi : Safe i) (h : order i < 0) : 1 ≤ count i := by
  simp only [order, axisOrder, count] at *
  have hτ := hi.2.1
  split_ifs at * <;> omega

theorem project_order {i : Ix} {a : R} {k : ℕ}
    (hn : (project (AddMonoidAlgebra.single i a)).coeff (-(k:ℤ)) ≠ 0) :
    order i ≤ -(k : ℤ) :=
  le_of_not_gt fun h => hn (project_single_zero _ _ h)

variable [Algebra ℚ R] {x j q p e g b a : R} {n k : ℕ} {i : Ix}

/-- A nonzero contribution to the pole of order k has at least one active
axis and its weight exceeds k by at least the number of active axes. -/
theorem support (hk : 0 < k)
    (hi : i ∈ (PowerSeries.coeff n (PowerSeries.logOf (symbol x j q p e g b))).coeff.support)
    (hn : (project (AddMonoidAlgebra.single i a)).coeff (-(k:ℤ)) ≠ 0) :
    1 ≤ count i ∧ (k:ℤ)+count i ≤ i.1 := by
  have hs := log_support _ _ _ _ _ _ _ n i hi
  have ho := project_order hn
  have hl := hs.lower
  exact ⟨hs.nonempty (by omega), by omega⟩

/-- At the first weight, only the leading coefficient on one active
axis can occur. Equality holds in the augmented-weight bound. -/
theorem support_lower (hk : 0 < k)
    (hi : i ∈ (PowerSeries.coeff n (PowerSeries.logOf (symbol x j q p e g b))).coeff.support)
    (hn : (project (AddMonoidAlgebra.single i a)).coeff (-(k:ℤ)) ≠ 0)
    (hw : i.1 = (k:ℤ)+1) :
    count i = 1 ∧ i.1+i.2.1 = 2*(cost i : ℤ) ∧
    (project (AddMonoidAlgebra.single i a)).coeff (-(k:ℤ)) = a * lead R i := by
  obtain ⟨hc,hd⟩ := support hk hi hn
  have hl := (log_support _ _ _ _ _ _ _ n i hi).lower
  have ho := project_order hn
  have h := order_cost i
  refine ⟨by omega, by omega, ?_⟩
  rw [show -(k:ℤ) = order i by omega, project_single_head]

/-- At the second weight either two axes lead together, one axis
leads with a unit of slack, or one axis uses the next coefficient.
In the final case the rank includes derivatives on inactive axes. -/
theorem support_upper (hk : 0 < k)
    (hi : i ∈ (PowerSeries.coeff n (PowerSeries.logOf (symbol x j q p e g b))).coeff.support)
    (hn : (project (AddMonoidAlgebra.single i a)).coeff (-(k:ℤ)) ≠ 0)
    (hw : i.1 = (k:ℤ)+2) :
    let c := (project (AddMonoidAlgebra.single i a)).coeff (-(k:ℤ))
    (count i = 2 ∧ i.1+i.2.1 = 2*(cost i : ℤ) ∧ c = a * lead R i) ∨
    (count i = 1 ∧ i.1+i.2.1 = 2*(cost i : ℤ)+1 ∧ c = a * lead R i) ∨
    (count i = 1 ∧ i.1+i.2.1 = 2*(cost i : ℤ) ∧ 2*c = -(rank i : R) * (a * lead R i)) := by
  dsimp only
  obtain ⟨hc,hd⟩ := support hk hi hn
  have hl := (log_support _ _ _ _ _ _ _ n i hi).lower
  have ho := project_order hn
  have h := order_cost i
  by_cases he : -(k:ℤ) = order i
  · rw [he, project_single_head]
    by_cases ht : count i = 2
    · exact .inl ⟨ht, by omega, rfl⟩
    · exact .inr (.inl ⟨by omega, by omega, rfl⟩)
  · refine .inr (.inr ⟨by omega, by omega, ?_⟩)
    rw [show -(k:ℤ) = order i+1 by omega, project_single_next]

end Cone
end Turns.ReversalMoment
