import Turns.Decay
import Turns.LeadingWeights
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# One-axis projection at the straight pole

Write Δ = (1-p)(1-q), pq = X, τ = 1-X, and G = τ/Δ. The single-axis
constant term keeps equal powers in p and q. The Laurent polynomial below
represents CT(G^n Δ^m). Its expansion is proved in CycleTraceAxisSeries.
-/

noncomputable section
namespace Turns.Leading
open scoped LaurentPolynomial Polynomial
open LaurentPolynomial

variable (R : Type*) [CommRing R]

/-- The numerator in X of the diagonal series. -/
def axisPoly (a : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (a+1), Polynomial.C ((a.choose j : R)^2) * Polynomial.X ^ j

/-- A single signed displacement variable, after both phase powers cancel.
Positive Δ powers give a polynomial. For a negative power the numerator is
the same polynomial with a different index. -/
def axisCT (n m : ℕ) : R[T;T⁻¹] :=
  if n ≤ m then
    ((axisPoly R (m-n)).comp (1 - Polynomial.X)).toLaurent * T (n : ℤ)
  else
    ((axisPoly R (n-m-1)).comp (1 - Polynomial.X)).toLaurent *
      T ((n : ℤ) - (2*((n-m : ℕ) : ℤ)-1))

theorem axisPoly_one (a : ℕ) :
    (axisPoly R a).eval 1 = (axisNumerator (a+1) : R) := by
  simp [axisPoly, axisNumerator, Polynomial.eval_finsetSum]

theorem axisPoly_below (a : ℕ) (t i : ℤ) (hi : i < t) :
    (((axisPoly R a).comp (1 - Polynomial.X)).toLaurent * T t).coeff i = 0 := by
  rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
    ← Finsupp.notMem_support_iff, support_coeff_toLaurent]
  rintro h
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
  change (j : ℤ) = i + -t at hj
  omega

private theorem zero_toLaurent (p : R[X]) : p.toLaurent.coeff 0 = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.eval_add]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Polynomial.eval_monomial]
    cases n <;> simp
    intro h
    omega

theorem axisPoly_at (a : ℕ) (t : ℤ) :
    (((axisPoly R a).comp (1 - Polynomial.X)).toLaurent * T t).coeff t =
      (axisNumerator (a+1) : R) := by
  rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, add_neg_cancel,
    zero_toLaurent, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, sub_zero, axisPoly_one]

theorem axisCT_bound (n m : ℕ) (i : ℤ) (hi : i < -((n - 1 : ℕ) : ℤ)) :
    (axisCT R n m).coeff i = 0 := by
  unfold axisCT
  split <;> apply axisPoly_below <;> omega

theorem axisCT_top (n m : ℕ) (hn : 0 < n) :
    (axisCT R n m).coeff (-((n - 1 : ℕ) : ℤ)) =
      if m = 0 then (axisNumerator n : R) else 0 := by
  unfold axisCT
  by_cases hm : m = 0
  · subst m
    rw [ite_eq_right (by omega : ¬ n ≤ 0), ite_eq_left rfl,
      show (n : ℤ) - (2*((n-0 : ℕ) : ℤ)-1) = -((n-1 : ℕ) : ℤ) by omega,
      axisPoly_at, show n - 0 - 1 + 1 = n by omega]
  · rw [ite_eq_right hm]
    split <;> apply axisPoly_below <;> omega

theorem axisCT_zero (m : ℕ) :
    (axisCT R 0 m).coeff 0 = ((2 * m).choose m : R) := by
  rw [axisCT, ite_eq_left (Nat.zero_le _), Nat.cast_zero, axisPoly_at,
    Nat.sub_zero, axisNumerator_succ]

def axisCTDeriv (n m : ℕ) : R[T;T⁻¹] :=
  -2 * T (-1) * axisCT R n m + axisCT R n m + axisCT R (n+1) m

theorem axisCTDeriv_coeff (n m : ℕ) (i : ℤ) :
    (axisCTDeriv R n m).coeff i =
      -2 * (axisCT R n m).coeff (i + 1) + (axisCT R n m).coeff i +
      (axisCT R (n+1) m).coeff i := by
  rw [axisCTDeriv, show (-2 : R[T;T⁻¹]) = C (-2) by rw [map_neg, map_ofNat], ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.add_apply, AddMonoidAlgebra.coeff_single_mul_apply, neg_neg, add_comm (1 : ℤ)]

theorem axisCTDeriv_bound (n m : ℕ) (i : ℤ) (hn : 0 < n) (hi : i < -(n : ℤ)) :
    (axisCTDeriv R n m).coeff i = 0 := by
  rw [axisCTDeriv_coeff, axisCT_bound R n m (i+1) (by omega),
    axisCT_bound R n m i (by omega), axisCT_bound R (n+1) m i (by omega)]
  simp

theorem axisCTDeriv_top (n m : ℕ) (hn : 0 < n) :
    (axisCTDeriv R n m).coeff (-(n : ℤ)) =
      if m = 0 then (axisNumerator (n+1) : R) - 2 * axisNumerator n else 0 := by
  rw [axisCTDeriv_coeff, axisCT_bound R n m (-(n : ℤ)) (by omega),
    show -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) by omega, axisCT_top R n m hn]
  have hh := axisCT_top R (n+1) m (by omega)
  rw [Nat.add_sub_cancel] at hh
  rw [hh]
  split <;> ring

end Turns.Leading

