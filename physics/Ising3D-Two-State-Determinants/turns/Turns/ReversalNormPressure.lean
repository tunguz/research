import Turns.ReversalNormPeriod
import Turns.PressureTwentyFour

/-!
# The pressure side of all seven isolated-point tests

The lift is the actual cubic pressure exponential. We use its coefficients
only through degree 24, before cubing. A consistency test eliminates the
unknown rescaling in every extension field of characteristic three.
-/

namespace Turns.ReversalNorm
open PowerSeries
noncomputable section

/-- Coefficients at multiples of eighteen in a power of the cubic-pressure
approximation after cubing. The values in ℕ are reduced only at the end. -/
def powered : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | j+1, n => powered j n + (if 18 ≤ n then powered j (n-18) else 0)
      + (if 36 ≤ n then powered j (n-36) else 0)
      + (if 72 ≤ n then 2 * powered j (n-72) else 0)

variable {F : Type*} [Field F]
private def shape (n : ℕ) : PowerSeries F :=
  1 + X^n + X^(2*n) + 2 * X^(4*n)

private theorem shape_coeff (j n : ℕ) :
    coeff n ((shape 18 : PowerSeries F) ^ j) = (powered j n : F) := by
  induction j generalizing n with
  | zero => simp [powered, PowerSeries.coeff_one]
  | succ j ih =>
    rw [pow_succ, show (shape 18 : PowerSeries F) = 1 + X^18 + X^36 + 2 * X^72 by rfl,
      mul_add, mul_add, mul_add, mul_one, mul_left_comm _ (2 : PowerSeries F),
      map_add, map_add, map_add, coeff_mul_X_pow', coeff_mul_X_pow',
      show (2 : PowerSeries F) = ((2 : ℕ) : PowerSeries F) by simp, coeff_natCast_mul,
      coeff_mul_X_pow', powered]
    change (coeff n (shape 18 ^ j) + (if 18 ≤ n then coeff (n-18) (shape 18 ^ j) else 0) +
      (if 36 ≤ n then coeff (n-36) (shape 18 ^ j) else 0) +
      2 * (if 72 ≤ n then coeff (n-72) (shape 18 ^ j) else 0) : F) = _
    simp only [ih, Nat.cast_add]
    split_ifs <;> simp

variable [CharP F 3]

private theorem shape_cube : (shape 6 : PowerSeries F) ^ 3 = shape 18 := by
  let : CharP F⟦X⟧ 3 := charP_of_injective_ringHom C_injective 3
  have h₂ : (2 : PowerSeries F)^3 = 2 := by
    simpa only [one_pow, one_add_one_eq_two] using add_pow_char (1 : PowerSeries F) 1 3
  simp only [shape, add_pow_char _ _ 3, one_pow, mul_pow, h₂, ← pow_mul]

private theorem pressure_cube :
    Same ((PowerSeries.map (Int.castRingHom F) Euler.pressureUnit) ^ 3) (shape 18) := by
  let : CharP F⟦X⟧ 3 := charP_of_injective_ringHom C_injective 3
  have he : 25 ≤ (PowerSeries.map (Int.castRingHom F) Euler.pressureUnit - shape 6).order := by
    apply nat_le_order _ 25
    intro n hn
    rw [map_sub, sub_eq_zero, coeff_map]
    change ((coeff n Euler.pressureUnit : ℤ) : F) = _
    rw [CharP.intCast_eq_intCast_mod F 3, Nat.cast_ofNat,
      Pressure.exp_mod_three_le_twenty_four _ (by omega)]
    simp only [shape, two_mul (X ^ _ : PowerSeries F), map_add, coeff_one, coeff_X_pow]
    interval_cases n <;> norm_num
  unfold Same
  rw [← shape_cube, ← sub_pow_char, order_pow, nsmul_eq_mul]
  exact le_trans (show (73 : ℕ∞) ≤ (↑(3 : ℕ) : ℕ∞) * 25 by decide) (mul_le_mul_right he _)

theorem pressure_power (s : F) (j n : ℕ) (hn : n ≤ 72) :
    coeff n ((Euler.scaledUnit s) ^ (3 * j)) = s ^ n * (powered j n : F) := by
  rw [Euler.scaledUnit, ← map_pow, coeff_rescale, pow_mul,
    (pressure_cube.pow j).coeffs n hn, shape_coeff]

end
end Turns.ReversalNorm
