import Turns.CircuitDenominator

/-!
# Scaled integrality of the logarithmic derivative

Multiplying a series by an integral unit preserves the first failure of integrality,
since that coefficient has a unique term of negative scaled valuation. This gives
division by a unit, and hence integrality of the logarithmic derivative, without
constructing an extension of the coefficient field.
-/

namespace Turns.Circuit

open Finset PowerSeries

variable {p : ℕ} [Fact p.Prime] {β : ℚ} {A V : PowerSeries ℚ}

/-- Division by a scaled integral series with constant term one preserves
scaled integrality. -/
theorem ScaleIntegral.of_mul (h : ScaleIntegral p β A) (hA : constantCoeff A = 1)
    (hVA : ScaleIntegral p β (V * A)) : ScaleIntegral p β V := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_contra! hneg
    let f : ℕ × ℕ → ℚ := fun ij => coeff ij.1 V * coeff ij.2 A
    have hlead : f (n, 0) = coeff n V := by
      simp [f, coeff_zero_eq_constantCoeff_apply, hA]
    have hsmall (ij : ℕ × ℕ) (hij : ij ∈ antidiagonal n) (hne : ij ≠ (n, 0))
        (hf : f ij ≠ 0) :
        (padicValRat p (coeff n V) : ℚ) < (padicValRat p (f ij) : ℚ) := by
      have he := mem_antidiagonal.mp hij
      have hi : ij.1 < n := by
        by_contra! hge
        exact hne (Prod.ext (by omega) (by omega))
      unfold f at hf ⊢
      have hv := left_ne_zero_of_mul hf
      have ha := right_ne_zero_of_mul hf
      rw [padicValRat.mul hv ha, Int.cast_add]
      rw [← congrArg (fun i : ℕ => (i : ℚ)) he, Nat.cast_add, add_mul] at hneg
      linarith only [ih _ hi hv, h _ ha, hneg]
    obtain ⟨hs, he⟩ := valuation_sum_exact (f := f) (i := (n, 0))
      (mem_antidiagonal.mpr (Nat.add_zero n)) (hlead.symm ▸ hn)
      (congrArg (fun x => (padicValRat p x : ℚ)) hlead) hsmall
    have hval := hVA n
    rw [coeff_mul] at hval
    specialize hval hs
    rw [← he] at hneg
    exact hneg.not_ge hval

/-- The Euler operator multiplies a coefficient by its degree, an integer. -/
theorem ScaleIntegral.X_derivative (h : ScaleIntegral p β A) :
    ScaleIntegral p β (X * derivative A) := by
  intro n hn
  have he : coeff n (X * derivative A) = coeff n A * (n : ℚ) := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]
  rw [he] at hn ⊢
  have ha := left_ne_zero_of_mul hn
  rw [padicValRat.mul ha (right_ne_zero_of_mul hn), padicValRat.of_nat, Int.cast_add,
    Int.cast_natCast]
  linarith only [h n ha, Nat.cast_nonneg (α := ℚ) (multiplicity p n)]

/-- If `A` is integral at scale `β`, so is its logarithmic derivative `X A'/A`. -/
theorem ScaleIntegral.euler (h : ScaleIntegral p β A) (hA : constantCoeff A = 1)
    (he : V * A = X * derivative A) : ScaleIntegral p β V :=
  h.of_mul hA (he.symm ▸ h.X_derivative)

end Turns.Circuit
