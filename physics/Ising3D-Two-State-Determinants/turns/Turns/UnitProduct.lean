import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Parameter derivatives of a unit prescribed by its logarithmic derivative

The derivative with respect to a turn parameter is determined by an inhomogeneous
linear equation in the length variable. The product of the unit and the derivative
of the log satisfies the same equation with the same initial condition. This
comparison over integral polynomials is made before reduction to a finite field.
-/

noncomputable section
namespace Turns.Unit

open PowerSeries
open MvPolynomial (pderiv pderiv_one pderiv_mul)

private lemma coeff_product {R : Type*} [CommRing R] (n : ℕ) (f g : R⟦X⟧) :
    coeff n (f * g) = ∑ k ∈ Finset.range (n+1), coeff k f * coeff (n-k) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma unique_solution {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {a b f g : R⟦X⟧} (hf : d⁄dX f = b + a * f) (hg : d⁄dX g = b + a * g)
    (h : constantCoeff f = constantCoeff g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h
    | succ n =>
      have hn : (n : R) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      apply mul_right_cancel₀ hn
      rw [← coeff_derivative, ← coeff_derivative, hf, hg, map_add, map_add,
        coeff_product, coeff_product]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih (n-k) (by omega)]

/-- Formal parameter differentiation cancels the degree in the log coefficients.
No hypothesis on degree zero of `m` or `d` is needed. -/
theorem pderiv_unit {σ : Type*} (j : σ) (u m d : ℕ → MvPolynomial σ ℤ)
    (hu : u 0 = 1)
    (hu' : ∀ n : ℕ, ((n+1 : ℕ) : MvPolynomial σ ℤ) * u (n+1) =
      ∑ k ∈ Finset.range (n+1), m (k+1) * u (n-k))
    (hd : ∀ n : ℕ, pderiv j (m (n+1)) = ((n+1 : ℕ) : MvPolynomial σ ℤ) * d (n+1)) :
    ∀ n : ℕ, pderiv j (u (n+1)) = ∑ k ∈ Finset.range (n+1), d (k+1) * u (n-k) := by
  let A := mk fun k => m (k+1)
  let U := mk u
  let G := mk fun k => pderiv j (u k)
  let D := X * mk fun k => d (k+1)
  have hU : d⁄dX U = A * U := by
    apply PowerSeries.ext
    intro n
    rw [coeff_derivative, coeff_product, mul_comm]
    simpa only [U, A, coeff_mk, Nat.cast_succ] using hu' n
  have hG : d⁄dX G = d⁄dX D * U + A * G := by
    apply PowerSeries.ext
    intro n
    rw [coeff_derivative, mul_comm, map_add, coeff_product, coeff_product]
    have h := congrArg (pderiv j) (hu' n)
    simp only [pderiv_mul, Derivation.map_natCast, zero_mul, zero_add, map_sum,
      hd, Finset.sum_add_distrib] at h
    simpa only [U, A, D, G, coeff_mk, coeff_derivative, coeff_succ_X_mul, Nat.cast_succ, mul_comm]
      using h
  have hDU : d⁄dX (D * U) = d⁄dX D * U + A * (D * U) := by
    rw [Derivation.leibniz, hU, smul_eq_mul, smul_eq_mul]
    ac_rfl
  have h : G = D * U := unique_solution hG hDU (by simp [G, D, hu])
  intro n
  have e := congrArg (coeff (n+1)) h
  unfold G D U at e
  rw [coeff_mk, mul_assoc, coeff_succ_X_mul, coeff_product] at e
  simpa only [coeff_mk] using e

end Turns.Unit
