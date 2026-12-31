import Turns.EulerProduct

/-!
# Comparison of integral logarithmic derivatives before reduction

An identity with a rational multiplier gives equality of positive powers,
or a product equal to one. This uses characteristic zero only in the final
uniqueness step. The resulting identities can then be reduced modulo a prime.
-/

namespace Turns.Euler

open PowerSeries

variable {R : Type*} [CommRing R] {A B V W : PowerSeries R}

private theorem derivative_product (ha : V * A = X * derivative A)
    (hb : W * B = X * derivative B) :
    (V + W) * (A * B) = X * derivative (A * B) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  calc
    _ = V * A * B + W * B * A := by ring
    _ = _ := by rw [ha, hb]; ring

private theorem derivative_power (ha : V * A = X * derivative A) (n : ℕ) :
    (n : PowerSeries R) * V * A ^ n = X * derivative (A ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact derivative_product ih ha

private theorem derivative_ratio (ha : V * A = X * derivative A)
    (hc : constantCoeff A = 1) :
    ∃ B : PowerSeries R, A * B = 1 ∧ constantCoeff B = 1 ∧
      -V * B = X * derivative B := by
  obtain ⟨B, hB⟩ := (isUnit_iff_constantCoeff.mpr (hc.symm ▸ isUnit_one) :
    IsUnit A).exists_right_inv
  refine ⟨B, hB, ?_, ?_⟩
  · simpa only [map_mul, hc, one_mul, map_one] using congrArg constantCoeff hB
  · have hd := congrArg (fun F => X * derivative F) hB
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_one, mul_zero, mul_add,
      mul_left_comm X A, mul_left_comm X B, ← ha] at hd
    apply (isUnit_iff_constantCoeff.mpr (hc.symm ▸ isUnit_one) : IsUnit A).mul_left_cancel
    rw [eq_neg_of_add_eq_zero_left hd]
    ring

variable [IsDomain R] [CharZero R]

private theorem eq_one_of_derivative {F : PowerSeries R}
    (h : (0 : PowerSeries R) * F = X * derivative F) (hc : constantCoeff F = 1) :
    F = 1 := by
  apply derivative.ext _ (hc.trans (map_one _).symm)
  apply X_pow_mul_cancel (k := 1)
  rw [pow_one, ← h, derivative_one, mul_zero, zero_mul]

theorem eq_of_logDerivative (ha : V * A = X * derivative A)
    (hb : V * B = X * derivative B) (hA : constantCoeff A = 1)
    (hB : constantCoeff B = 1) :
    A = B := by
  obtain ⟨C, hC, hc, he⟩ := derivative_ratio hb hB
  have hd := derivative_product ha he
  rw [add_neg_cancel] at hd
  have h := eq_one_of_derivative hd (by rw [map_mul, hA, hc, one_mul])
  exact (isUnit_iff_constantCoeff.mpr (hc.symm ▸ isUnit_one) : IsUnit C).mul_right_cancel
    (h.trans hC.symm)

/-- The two alternatives encode both possible signs of the multiplier. -/
theorem powers_of_logDerivative (ha : V * A = X * derivative A)
    (hb : W * B = X * derivative B) (hA : constantCoeff A = 1)
    (hB : constantCoeff B = 1) {a b : ℕ}
    (he : (a : PowerSeries R) * V = (b : PowerSeries R) * W ∨
      (a : PowerSeries R) * V + (b : PowerSeries R) * W = 0) :
    A ^ a = B ^ b ∨ A ^ a * B ^ b = 1 := by
  have hf := derivative_power ha a
  have hg := derivative_power hb b
  rcases he with he | he
  · rw [he] at hf
    exact Or.inl (eq_of_logDerivative hf hg (by simp [hA]) (by simp [hB]))
  · have hd := derivative_product hf hg
    rw [he] at hd
    exact Or.inr (eq_one_of_derivative hd (by simp [hA, hB]))

end Turns.Euler
