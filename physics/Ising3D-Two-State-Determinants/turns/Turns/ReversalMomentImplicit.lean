import Turns.AxisLog
import Mathlib.Algebra.Module.Rat
import Turns.Decay
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Implicit factor of a parameter expansion at the last pole

We use the power series variable to mark total parameter degree, the polynomial
variable D for one active axis. The recursion is defined over an arbitrary
commutative ring, so the root and quotient are integral when the input is.
-/
noncomputable section
namespace Turns.ReversalMoment.Implicit

open PowerSeries Finset
open scoped Polynomial LaurentPolynomial
open LaurentPolynomial (T)

variable {R : Type*} [CommRing R]

/-- Remove all product terms known from lower parameter degrees. -/
def rem (P : R[X]⟦X⟧) (n : ℕ) : R[X] :=
  coeff (n+1) P - match n with
    | 0 => 0
    | m+1 => ∑ i ∈ (antidiagonal m).attach,
      Polynomial.C ((rem P i.val.1).coeff 0) * (rem P i.val.2).divX
termination_by n
decreasing_by
  all_goals
    have h := mem_antidiagonal.mp i.property
    omega

def a (P : R[X]⟦X⟧) : R⟦X⟧ := mk fun n => (rem P n).coeff 0
def b (P : R[X]⟦X⟧) : R[X]⟦X⟧ := mk fun n => (rem P n).divX
def root (P : R[X]⟦X⟧) : R⟦X⟧ := -(X * a P)
def factor (P : R[X]⟦X⟧) : R[X]⟦X⟧ := 1 + X * b P

@[simp] theorem root_const (P : R[X]⟦X⟧) : constantCoeff (root P) = 0 := by
  simp [root]

@[simp] theorem factor_const (P : R[X]⟦X⟧) : constantCoeff (factor P) = 1 := by
  simp [factor]

theorem rem_succ (P : R[X]⟦X⟧) (n : ℕ) :
    rem P (n+1) = coeff (n+2) P -
      coeff n (PowerSeries.map Polynomial.C (a P) * b P) := by
  rw [rem, coeff_mul]
  conv_rhs => rw [← sum_attach]
  simp only [a, b, coeff_mk, PowerSeries.coeff_map]

theorem factors (P : R[X]⟦X⟧) (hp : constantCoeff P = Polynomial.X) :
    P = (C Polynomial.X - PowerSeries.map Polynomial.C (root P)) * factor P := by
  let A := PowerSeries.map Polynomial.C (a P)
  rw [root, factor, map_neg, map_mul, map_X, sub_neg_eq_add]
  rw [show (C Polynomial.X + X * A) * (1 + X * b P) =
      C Polynomial.X + X * (C Polynomial.X * b P + A + X * (A * b P)) by ring]
  apply PowerSeries.ext
  rintro (_ | n)
  · simp [hp]
  rw [map_add, coeff_C, ite_eq_right (by omega), zero_add, coeff_succ_X_mul, map_add]
  have he : coeff n (C Polynomial.X * b P + A) = rem P n := by
    rw [map_add, coeff_C_mul, b, coeff_mk]
    dsimp only [A, a]
    rw [PowerSeries.coeff_map, coeff_mk, Polynomial.X_mul_divX_add]
  rw [he]
  cases n with
  | zero => simp [rem]
  | succ n => rw [rem_succ, coeff_succ_X_mul, sub_add_cancel]

def normalized (P : R[X]⟦X⟧) : R[T;T⁻¹]⟦X⟧ :=
  C (T (-1)) * PowerSeries.map Polynomial.toLaurent P

def simple (η : R⟦X⟧) : R[T;T⁻¹]⟦X⟧ :=
  PowerSeries.map LaurentPolynomial.C η * C (T (-1))

theorem normalized_eq (P : R[X]⟦X⟧) (hp : constantCoeff P = Polynomial.X) :
    normalized P = (1 - simple (root P)) * PowerSeries.map Polynomial.toLaurent (factor P) := by
  have h : PowerSeries.map Polynomial.toLaurent (PowerSeries.map Polynomial.C (root P)) =
      PowerSeries.map LaurentPolynomial.C (root P) := by
    ext n : 1
    simp [PowerSeries.coeff_map]
  conv_lhs => rw [normalized, factors P hp, map_mul, ← mul_assoc, map_sub, map_C,
    Polynomial.toLaurent_X, h, mul_sub, ← map_mul, ← LaurentPolynomial.T_add,
    neg_add_cancel, LaurentPolynomial.T_zero, map_one, mul_comm (C (T (-1)))]
  rfl

def atD (k : ℤ) : R[T;T⁻¹] →+ R where
  toFun x := x.coeff k
  map_zero' := rfl
  map_add' _ _ := rfl

theorem atD_laurent (p : R[X]) {k : ℤ} (hk : k < 0) :
    atD k (Polynomial.toLaurent p) = 0 := by
  change (Polynomial.toLaurent p).coeff k = 0
  rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
  rintro h
  obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp h
  exact hk.not_ge (Int.natCast_nonneg n)

theorem simple_coeff (η : R⟦X⟧) (n j m : ℕ) :
    atD (-(j : ℤ)) (coeff n ((simple η)^m)) = if m = j then coeff n (η^j) else 0 := by
  rw [simple, mul_pow, ← map_pow, ← map_pow, coeff_mul_C, PowerSeries.coeff_map,
    LaurentPolynomial.T_pow, ← LaurentPolynomial.single_eq_C_mul_T]
  change (AddMonoidAlgebra.single ((m:ℤ)* -1) (coeff n (η^m))).coeff (-(j : ℤ)) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases he : m = j
  · subst m; simp
  · rw [ite_eq_right he, ite_eq_right (by omega)]


variable [Algebra ℚ R]

theorem regular_log (P : R[X]⟦X⟧) {k : ℤ} (hk : k < 0) (n : ℕ) :
    atD k (coeff n (logOf (PowerSeries.map Polynomial.toLaurent (factor P)))) = 0 := by
  have h : PowerSeries.map Polynomial.toLaurent (logOf (factor P)) =
      logOf (PowerSeries.map Polynomial.toLaurent (factor P)) := by
    have hs : HasSubst (factor P - 1) := .of_constantCoeff_zero' (by simp)
    rw [logOf_eq, logOf_eq, ← map_one (PowerSeries.map Polynomial.toLaurent), ← map_sub]
    exact (map_subst (h := Polynomial.toLaurent) hs (log R[X])).trans
      (by rw [PowerSeries.map_log]; rfl)
  rw [← h, PowerSeries.coeff_map, atD_laurent _ hk]

/-- Extraction of the full negative D part from the formal logarithm.
No interchange of limits is required. The parameter degree n truncates the sum. -/
theorem negative_log (P : R[X]⟦X⟧) (hp : constantCoeff P = Polynomial.X)
    (n j : ℕ) (hj : 0 < j) :
    atD (-(j : ℤ)) (coeff n (-logOf (normalized P))) =
      ((1 / (j : ℚ)) • coeff n (root P^j)) := by
  have hs : constantCoeff (simple (root P)) = 0 := by simp [simple,root]
  rw [normalized_eq P hp, Axis.logOf_mul _ _ (by simp [hs]) (by simp [factor]), map_neg, map_neg,
    map_add, map_add, regular_log _ (by omega) n, add_zero,
    Axis.coeff_log_complement _ hs, map_sum, sum_eq_single j]
  · rw [← Algebra.smul_def, map_rat_smul, simple_coeff, ite_eq_left rfl, ← neg_smul,
      ← neg_div, neg_neg]
  · intro m _ hm
    rw [← Algebra.smul_def, map_rat_smul, simple_coeff, ite_eq_right hm, smul_zero]
  · intro h
    have hn : n < j := by simp at h; omega
    obtain ⟨g,hg⟩ := X_dvd_iff.mpr (root_const P)
    rw [← Algebra.smul_def, map_rat_smul, simple_coeff, ite_eq_left rfl, hg, mul_pow,
      coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]

end Turns.ReversalMoment.Implicit
