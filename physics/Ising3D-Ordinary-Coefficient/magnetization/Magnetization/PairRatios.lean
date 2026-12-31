import Magnetization.Pairs

/-!
# Empty-pair probabilities under sampling without replacement

The one-slot miss probability decreases when an unmarked slot is discarded.
Applying this twice bounds the probability that two specified pairs are
empty and gives the sign of the covariance used in Proposition 2.2.
-/

noncomputable section
namespace Magnetization.Pairs

/-- The probability of leaving a specified slot unmarked among `m` slots.
Natural subtraction also gives zero if there are too few slots. -/
private def miss (m j : ℕ) : ℝ := (↑(m-j) : ℝ) / m

private theorem miss_nonneg (m j : ℕ) : 0 ≤ miss m j := by
  unfold miss
  positivity

private theorem miss_le_one {m : ℕ} (hm : 0 < m) (j : ℕ) : miss m j ≤ 1 := by
  rw [miss, div_le_iff₀ (by positivity : (0:ℝ) < m), one_mul]
  exact_mod_cast Nat.sub_le m j

private theorem miss_eq {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    miss m j = 1 - j / (m:ℝ) := by
  rw [miss, Nat.cast_sub hj, sub_div, div_self (by positivity : (m:ℝ) ≠ 0)]

private theorem miss_mono {m M : ℕ} (hm : 0 < m) (h : m ≤ M) (j : ℕ) :
    miss m j ≤ miss M j := by
  by_cases hj : j ≤ m
  · rw [miss_eq hm hj, miss_eq (hm.trans_le h) (hj.trans h)]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast h)) _
  · rw [miss, Nat.sub_eq_zero_of_le (by omega : m ≤ j), Nat.cast_zero, zero_div]
    exact miss_nonneg M j

private theorem choose_miss {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ((m-1).choose j : ℝ) = miss m j * (m.choose j : ℝ) := by
  have h := Nat.choose_mul_succ_eq (m-1) j
  rw [Nat.sub_add_cancel hm] at h
  rw [miss, mul_comm, ← mul_div_assoc, eq_div_iff (by positivity : (m:ℝ) ≠ 0)]
  exact_mod_cast h

private theorem choose_miss_pair {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    ((m-2).choose j : ℝ) = miss m j * miss (m-1) j * (m.choose j : ℝ) := by
  rw [show m-2 = m-1-1 by omega, choose_miss (by omega : 0 < m-1),
      choose_miss (by omega : 0 < m)]
  ring

private theorem emptyMean_eq (n j : ℕ) (hn : 0 < n) (hj : j ≤ 6*n) :
    emptyMean n j = miss (6*n) j * miss (6*n-1) j := by
  have hc : ((6*n).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  rw [emptyMean, choose_miss_pair (by omega : 2 ≤ 6*n), mul_div_cancel_right₀ _ hc]

theorem emptyMean_mem (n j : ℕ) (hn : 0 < n) (hj : j ≤ 6*n) :
    emptyMean n j ∈ Set.Icc (0:ℝ) 1 := by
  rw [emptyMean_eq n j hn hj]
  exact ⟨mul_nonneg (miss_nonneg _ _) (miss_nonneg _ _),
    (mul_le_mul (miss_le_one (by omega) _) (miss_le_one (by omega) _)
      (miss_nonneg _ _) zero_le_one).trans_eq (one_mul 1)⟩

/-- For two specified distinct pairs the joint probability of emptiness
is at most the square of the one-pair probability, in counting form. -/
theorem emptyMean_second_mul (n j : ℕ) (hn : 0 < n) (hj : j ≤ 6*n) :
    (Nat.choose (6*n-4) j : ℝ) ≤ (emptyMean n j)^2 * (Nat.choose (6*n) j : ℝ) := by
  have h : miss (6*n-2) j * miss (6*n-2-1) j ≤ emptyMean n j := by
    rw [emptyMean_eq n j hn hj]
    exact mul_le_mul (miss_mono (by omega) (by omega) j)
      (miss_mono (by omega) (by omega) j) (miss_nonneg _ _) (miss_nonneg _ _)
  rw [show 6*n-4 = 6*n-2-2 by omega, choose_miss_pair (by omega : 2 ≤ 6*n-2),
    choose_miss_pair (by omega : 2 ≤ 6*n), ← emptyMean_eq n j hn hj, ← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (emptyMean_mem n j hn hj).1) (by positivity)

theorem emptyMean_second (n j : ℕ) (hn : 0 < n) (hj : j ≤ 6*n) :
    (Nat.choose (6*n-4) j : ℝ) / (Nat.choose (6*n) j : ℝ) ≤ (emptyMean n j)^2 := by
  have hc : (0:ℝ) < (6*n).choose j := by exact_mod_cast Nat.choose_pos hj
  exact (div_le_iff₀ hc).mpr (emptyMean_second_mul n j hn hj)

/-- Removing one unmarked slot changes the miss probability by at most
the reciprocal of the remaining number of slots. -/
private theorem miss_gap {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    miss m j - miss (m-1) j ≤ 1 / (↑(m-1) : ℝ) := by
  by_cases hj : j ≤ m-1
  · have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hd : (0:ℝ) < m-1 := by linarith
    have hj' : (j:ℝ) ≤ m := by exact_mod_cast (show j ≤ m by omega)
    rw [miss_eq (by omega : 0 < m) (by omega : j ≤ m), miss_eq (by omega) hj,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp
    linarith
  · have h0 : miss m j = 0 := by simp [miss, Nat.sub_eq_zero_of_le (by omega : m ≤ j)]
    rw [h0]
    exact (sub_nonpos.mpr (miss_nonneg (m-1) j)).trans (by positivity)

/-- Uniform finite-size error in replacing the mean empty-pair fraction by
the square of the unmarked fraction. -/
theorem emptyMean_error (n j : ℕ) (hn : 0 < n) (hj : j ≤ 6*n) :
    |emptyMean n j - (1 - j / (6 * (n:ℝ)))^2| ≤ 1 / (n:ℝ) := by
  have hm : miss (6*n) j = 1 - j / (6 * (n:ℝ)) := by
    rw [miss_eq (by omega) hj, Nat.cast_mul, Nat.cast_ofNat]
  rw [← hm, emptyMean_eq n j hn hj, sq, abs_sub_comm, ← mul_sub,
      abs_of_nonneg (mul_nonneg (miss_nonneg _ _) (sub_nonneg.mpr
        (miss_mono (by omega : 0 < 6*n-1) (by omega : 6*n-1 ≤ 6*n) j)))]
  calc
    _ ≤ 1 * (1 / (↑(6*n-1) : ℝ)) :=
      mul_le_mul (miss_le_one (by omega) _) (miss_gap (by omega) _)
        (sub_nonneg.mpr (miss_mono (by omega) (by omega) j)) zero_le_one
    _ ≤ _ := by
      rw [one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show n ≤ 6*n-1 by omega))

end Magnetization.Pairs
