import Ising.Shared.Foundations.Prelude

/-!
# Absorbing the cost of shifting the frequency index

In the outer half of the frequency range the rate `x = n I(j/n)` is at
least `n/4`. In the inner half one can use `z = a²/n ≤ x` directly.
Both estimates below spend exactly one thousandth of the exponent.
-/

namespace Magnetization

theorem frequency_absorb {x n : ℝ} (hn : 0 ≤ n) (hx : n / 4 ≤ x) :
    (2 * n) ^ 2 * (2 * n + 1) * (1 + n) ^ 2 ≤ (40000 : ℝ) ^ 5 * Real.exp (0.001 * x) := by
  have h : 2 * n + 1 ≤ 40000 * Real.exp (0.0002 * x) := by
    linarith [Real.add_one_le_exp (0.0002 * x)]
  calc
    _ ≤ (2 * n + 1) ^ 2 * (2 * n + 1) * (2 * n + 1) ^ 2 := by
      gcongr ?_ ^ 2 * _ * ?_ ^ 2 <;> linarith
    _ = (2 * n + 1) ^ 5 := by ring
    _ ≤ (40000 * Real.exp (0.0002 * x)) ^ 5 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2
      norm_num
      ring

theorem frequency_absorb_square {x z : ℝ} (hz : 0 ≤ z) (hx : z ≤ x) :
    (1 + z) ^ 2 ≤ (2000 : ℝ) ^ 2 * Real.exp (0.001 * x) := by
  have h : 1 + z ≤ 2000 * Real.exp (0.0005 * x) := by
    linarith [Real.add_one_le_exp (0.0005 * x)]
  calc
    _ ≤ (2000 * Real.exp (0.0005 * x)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2
      norm_num
      ring

end Magnetization
