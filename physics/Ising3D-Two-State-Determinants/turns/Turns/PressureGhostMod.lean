import Ising.Shared.Arithmetic.Integrality.GaussCongruence

/-!
# Logarithmic derivatives of congruent series

Suppose `P(t)` and `Q(t^p)` agree modulo `p` and both have constant term one.
The quotient has the form `1 + p J`. Its logarithmic derivative multiplied by
`t` agrees with `p t J'` modulo `p²`. At indices divisible by `p` that last
series vanishes modulo `p²` as well.
-/

namespace Turns.Pressure
open PowerSeries

/-- The integral logarithmic derivative multiplied by the variable. -/
noncomputable def ghostSeries (P : PowerSeries ℤ) : PowerSeries ℤ :=
  X * derivative P * invOfUnit P 1

theorem ghostSeries_mul (P : PowerSeries ℤ) (h₀ : constantCoeff P = 1) :
    ghostSeries P * P = X * derivative P := by
  rw [ghostSeries, mul_assoc, mul_comm (invOfUnit P 1), mul_invOfUnit P 1 (by simp [h₀]), mul_one]

/-- The congruence holds at every multiple of the expansion index. -/
theorem ghostSeries_mod_expand (P Q : PowerSeries ℤ) (hp : constantCoeff P = 1)
    (hq : constantCoeff Q = 1) (p : ℕ) (hp₀ : p ≠ 0)
    (h : ∀ k, (p : ℤ) ∣ coeff k (P - expand p hp₀ Q)) (n : ℕ) :
    (p : ℤ) ^ 2 ∣ coeff (p * n) (ghostSeries P) - p * coeff n (ghostSeries Q) := by
  let R := expand p hp₀ Q
  let U := invOfUnit R 1
  have hRU : R * U = 1 := mul_invOfUnit R 1 (by simp [R, hq])
  choose c hc using h
  have hdiff : P - R = (p : PowerSeries ℤ) * PowerSeries.mk c := by
    ext k
    rw [coeff_natCast_mul, coeff_mk]
    exact hc k
  let J := PowerSeries.mk c * U
  have hP : P = R * (1 + (p : PowerSeries ℤ) * J) := by
    unfold J
    rw [show R * (1 + (p : PowerSeries ℤ) * (PowerSeries.mk c * U)) =
        R + (p : PowerSeries ℤ) * PowerSeries.mk c * (R * U) by ring,
      hRU, mul_one, ← hdiff]
    ring
  let A := (p : PowerSeries ℤ) * expand p hp₀ (ghostSeries Q)
  have hA : A * R = X * derivative R := by
    rw [Ising3D.X_mul_derivative_expand, ← ghostSeries_mul Q hq, map_mul, ← mul_assoc]
  let T := ghostSeries P - A
  have hT : T * P = (p : PowerSeries ℤ) * (X * derivative J) * R := by
    rw [show T = ghostSeries P - A from rfl, sub_mul, ghostSeries_mul P hp, hP,
      Derivation.leibniz, map_add, derivative_one, Derivation.leibniz,
      Derivation.map_natCast, smul_zero, add_zero, zero_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc A R, hA]
    ring
  let K := X * derivative J * R * invOfUnit P 1
  have hK : T = (p : PowerSeries ℤ) * K := by
    rw [← mul_one T, ← mul_invOfUnit P 1 (by simp [hp]), ← mul_assoc, hT]
    unfold K
    ring
  have hTJ : T * (1 + (p : PowerSeries ℤ) * J) = (p : PowerSeries ℤ) * (X * derivative J) := by
    have hu := congrArg (· * U) hT
    rw [hP, mul_comm R (1 + _), ← mul_assoc T, mul_assoc _ R U,
      mul_assoc _ R U, hRU, mul_one, mul_one] at hu
    exact hu
  have hmain : T = (p : PowerSeries ℤ) * (X * derivative J) -
      ((p ^ 2 : ℕ) : PowerSeries ℤ) * (K * J) := by
    rw [← hTJ, Nat.cast_pow, hK]
    ring
  have he := congrArg (coeff (p * n)) hmain
  unfold T A at he
  rw [map_sub, coeff_natCast_mul, coeff_expand_mul, map_sub, coeff_natCast_mul,
    coeff_natCast_mul, Ising3D.coeff_X_mul_derivative, Nat.cast_mul, Nat.cast_pow] at he
  rw [he]
  exact ⟨n * coeff (p * n) J - coeff (p * n) (K * J), by ring⟩

/-- Cubic rotation reduces the coefficient at 12 to degree 4 modulo 9. -/
theorem ghostSeries_mod (P Q : PowerSeries ℤ) (hp : constantCoeff P = 1)
    (hq : constantCoeff Q = 1)
    (h : ∀ n, (3 : ℤ) ∣ coeff n (P - expand 3 three_ne_zero Q)) :
    (9 : ℤ) ∣ coeff 12 (ghostSeries P) - 3 * coeff 4 (ghostSeries Q) :=
  ghostSeries_mod_expand P Q hp hq 3 three_ne_zero h 4

end Turns.Pressure
