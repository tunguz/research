import Magnetization.Entropy

/-!
# Finite differences of the normalized binomial weights

The recurrence uses a polynomial identity, so the resulting difference
bounds hold at and beyond the last nonzero frequency as well.
-/

noncomputable section
namespace Magnetization

/-- The normalized activity weights `h_{n,j}` in §4. -/
def freqBinom (n j : ℕ) : ℝ :=
  ((2 * n).choose (n + j) : ℝ) / (2 * n).choose n

theorem freqBinom_nonneg (n j : ℕ) : 0 ≤ freqBinom n j := by
  unfold freqBinom
  positivity

theorem freqBinom_zero {n j : ℕ} (hj : n < j) : freqBinom n j = 0 := by
  simp [freqBinom, Nat.choose_eq_zero_of_lt (show 2 * n < n + j by omega)]

theorem freqBinom_recurrence (n j : ℕ) :
    freqBinom n (j + 1) * ((n : ℝ) + j + 1) = freqBinom n j * ((n : ℝ) - j) := by
  rcases le_or_gt j n with hj | hj
  · have he := Nat.choose_succ_right_eq (2 * n) (n + j)
    rw [show 2 * n - (n + j) = n - j by omega] at he
    unfold freqBinom
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Nat.cast_sub hj, ← Nat.add_assoc]
    congr 1
    exact_mod_cast he
  · rw [freqBinom_zero hj, freqBinom_zero (show n < j + 1 by omega), zero_mul, zero_mul]

theorem freqBinom_diff {n j : ℕ} (hn : 0 < n) :
    |freqBinom n (j + 1) - freqBinom n j| ≤
      freqBinom n j * ((2 * (j : ℝ) + 1) / n) := by
  have he : freqBinom n (j + 1) - freqBinom n j =
      -(freqBinom n j * (2 * (j : ℝ) + 1)) / (n + j + 1) := by
    rw [eq_div_iff (by positivity)]
    linear_combination freqBinom_recurrence n j
  have hp := freqBinom_nonneg n j
  rw [he, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem freqBinom_diff₂ {n j : ℕ} (hn : 0 < n) :
    |freqBinom n (j + 2) - 2 * freqBinom n (j + 1) + freqBinom n j| ≤
      freqBinom n j * (((2 * (j : ℝ) + 3) ^ 2 + 2 * n + 1) / (n : ℝ) ^ 2) := by
  have he : freqBinom n (j + 2) - 2 * freqBinom n (j + 1) + freqBinom n j =
      freqBinom n j * ((2 * (j : ℝ) + 1) * (2 * j + 3) - (2 * n + 1)) /
        (((n : ℝ) + j + 1) * (n + j + 2)) := by
    have hr := freqBinom_recurrence n (j + 1)
    rw [Nat.cast_add, Nat.cast_one] at hr
    rw [eq_div_iff (by positivity)]
    linear_combination
      ((n : ℝ) + j + 1) * hr - ((n : ℝ) + 3 * j + 5) * freqBinom_recurrence n j
  have hp := freqBinom_nonneg n j
  have hnum : |(2 * (j : ℝ) + 1) * (2 * j + 3) - (2 * n + 1)| ≤
      (2 * (j : ℝ) + 3) ^ 2 + 2 * n + 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hden : (n : ℝ) ^ 2 ≤ ((n : ℝ) + j + 1) * (n + j + 2) := by
    rw [sq]
    gcongr <;> linarith
  rw [he, abs_div, abs_mul, abs_of_nonneg hp,
    abs_of_nonneg (show 0 ≤ ((n : ℝ) + j + 1) * (n + j + 2) by positivity), ← mul_div_assoc]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hp) (by positivity) hden

end Magnetization
