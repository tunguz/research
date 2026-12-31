import Turns.Decay
import Turns.Walk
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring

/-!
# Opposite-ray moments

For arbitrary positive powers of the two opposite factors, the generating
function after diagonal extraction has denominator exponent one less than
the sum of the two powers. Pascal's identity proves the formula integrally,
including over the nonreduced rings used at finite precision.
-/

noncomputable section
namespace Turns.Decay.Moment

open PowerSeries Finset

variable (R : Type*) [CommRing R]

/-- One-axis diagonal after factoring out the substitution X = t². -/
def diagonal (a b : ℕ) : R⟦X⟧ :=
  mk (fun n ↦ ((a + n).choose a : R) * ((b + n).choose b : R))

/-- Finite numerator of the diagonal formula, encoded coefficientwise. -/
def numerator (a b : ℕ) : R⟦X⟧ :=
  mk (fun n ↦ (a.choose n : R) * b.choose n)

theorem numerator_eq_sum (a b : ℕ) :
    numerator R a b =
      ∑ i ∈ range (a + 1), C ((a.choose i : R) * b.choose i) * X ^ i := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [numerator, coeff_mk, map_sum]
  by_cases hn : n ≤ a
  · rw [sum_eq_single_of_mem n (by simpa using hn)]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro k _ hk
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hk), mul_zero]
  rw [Nat.choose_eq_zero_of_lt (by omega : a < n), Nat.cast_zero, zero_mul]
  symm
  refine sum_eq_zero fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : n ≠ k), mul_zero]

theorem numerator_at_one (m : ℕ) :
    (∑ i ∈ range (m + 1), (m.choose i : R) ^ 2) = ((2 * m).choose m : R) := by
  rw [← Nat.sum_range_choose_sq, Nat.cast_sum]
  simp only [Nat.cast_pow]

private theorem diagonal_rec (a b : ℕ) :
    (1 - X) * diagonal R (a+1) (b+1) =
      diagonal R a (b+1) + diagonal R (a+1) b - diagonal R a b := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sub_mul, one_mul, map_sub, map_sub, map_add]
  cases n with
  | zero => simp [diagonal]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [diagonal, coeff_mk, show a+1+n.succ = (a+n.succ).succ by omega,
      show b+1+n.succ = (b+n.succ).succ by omega, show a+1+n = a+n.succ by omega,
      show b+1+n = b+n.succ by omega, Nat.choose_succ_succ, Nat.cast_add]
    ring

private theorem numerator_rec (a b : ℕ) :
    numerator R (a+1) (b+1) =
      numerator R a (b+1) + numerator R (a+1) b - (1 - X) * numerator R a b := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sub_mul, one_mul, map_sub, map_add, map_sub]
  cases n with
  | zero => simp [numerator]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [numerator, coeff_mk, Nat.choose_succ_succ, Nat.cast_add]
    ring

private theorem diagonal_zero (b : ℕ) :
    (1-X)^(b+1) * diagonal R 0 b = numerator R 0 b := by
  rw [mul_comm]
  have hn : numerator R 0 b = 1 := by simp [numerator_eq_sum]
  rw [hn]
  simpa [diagonal] using mk_add_choose_mul_one_sub_pow_eq_one R b

theorem diagonal_formula (a b : ℕ) :
    (1-X)^(a+b+1) * diagonal R a b = numerator R a b := by
  induction a generalizing b with
  | zero => simpa using diagonal_zero R b
  | succ a ha =>
    induction b with
    | zero =>
      have hd : diagonal R (a+1) 0 = diagonal R 0 (a+1) := by
        simp [diagonal, mul_comm]
      have hn : numerator R (a+1) 0 = numerator R 0 (a+1) := by
        simp [numerator, mul_comm]
      rw [hd, hn, Nat.add_zero]
      exact diagonal_zero R (a+1)
    | succ b hb =>
      rw [numerator_rec, ← ha (b+1), ← hb, ← ha b]
      rw [show a.succ+b.succ+1 = (a+b+1+1)+1 by omega, pow_succ, mul_assoc,
        diagonal_rec, show a + (b+1) + 1 = a+b+1+1 by omega,
        show a.succ+b+1 = a+b+1+1 by omega, mul_sub, mul_add, pow_succ' _ (a+b+1)]
      ring

/-- The equal-power case j = m + 1 from the reversal paper. -/
theorem squared_diagonal (m : ℕ) :
    (1-X)^(2*m+1) * (mk fun n ↦ (((n+m).choose m : R)^2)) =
      ∑ i ∈ range (m+1), C ((m.choose i : R)^2) * X^i := by
  simpa only [diagonal, numerator_eq_sum, sq, two_mul, Nat.add_comm m] using
    diagonal_formula R m m

open scoped Polynomial

def numerator_polynomial (m : ℕ) : R[X] :=
  ∑ i ∈ range (m+1), Polynomial.C ((m.choose i : R)^2) * Polynomial.X^i

end Turns.Decay.Moment

