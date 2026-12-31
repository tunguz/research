import Magnetization.BinomialDifferences
import Magnetization.FrequencyAbsorb

/-!
# Moving the activity frequency by up to two indices

A second difference at frequency `j` can see a cutoff beginning at
`a ≤ j + 2`. We estimate the weight at `m = min (j + 2) n` and move back
using the exact binomial ratio. Even at the upper endpoint, the loss and
the polynomial factors from differentiation fit into the entropy margin.
-/

namespace Magnetization

private theorem freqBinom_move {n j m : ℕ} (hjm : j ≤ m) (hmj : m ≤ j + 2)
    (hmn : m ≤ n) {K : ℝ} (hK : 1 ≤ K)
    (hr : ∀ k : ℕ, k < m → (n : ℝ) + k + 1 ≤ K * (n - k)) :
    freqBinom n j ≤ K ^ 2 * freqBinom n m := by
  have hK₀ := zero_le_one.trans hK
  have step (k : ℕ) (hk : k < m) : freqBinom n k ≤ K * freqBinom n (k + 1) := by
    have h : (k : ℝ) < n := by exact_mod_cast hk.trans_le hmn
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
    rw [← freqBinom_recurrence]
    exact (mul_le_mul_of_nonneg_left (hr k hk) (freqBinom_nonneg _ _)).trans_eq
      (by ring)
  rcases (show m = j ∨ m = j + 1 ∨ m = j + 2 by omega) with rfl | h | h
  · exact le_mul_of_one_le_left (freqBinom_nonneg _ _) (one_le_pow₀ hK)
  · subst m
    exact (step j (by omega)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [hK]) (freqBinom_nonneg _ _))
  · subst m
    exact (step j (by omega)).trans
      ((mul_le_mul_of_nonneg_left (step (j + 1) (by omega)) hK₀).trans_eq
        (by rw [← mul_assoc, sq]))

/-- The shifted frequency estimate needed in the discrete product rule
of the group bound. It also covers the final two positions in the row. -/
theorem frequency_shift_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n j : ℕ} {a : ℝ}, 0 < n → j ≤ n → 1 ≤ a →
      a ≤ n → a ≤ (j : ℝ) + 2 →
      freqBinom n j * (1 + a ^ 2 / n) ^ 2 ≤
        C * Real.exp (-0.999 * n * entropy (a / n)) := by
  refine ⟨40000 ^ 5, by positivity, ?_⟩
  intro n j a hn hj ha han haj
  let m := min (j + 2) n
  have hjm : j ≤ m := by unfold m; omega
  have hmj : m ≤ j + 2 := min_le_left _ _
  have hmn : m ≤ n := min_le_right _ _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have ham : a ≤ (m : ℝ) := by
    unfold m
    rw [Nat.cast_min, Nat.cast_add, Nat.cast_ofNat]
    exact le_min haj han
  have ht : m / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr hm'⟩
  have hs : a / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (zero_le_one.trans ha) hn'.le, (div_le_one hn').mpr han⟩
  let x := (n : ℝ) * entropy (m / (n : ℝ))
  have hrate : (n : ℝ) * entropy (a / n) ≤ x :=
    mul_le_mul_of_nonneg_left (entropy_mono hs ht (div_le_div_of_nonneg_right ham hn'.le)) hn'.le
  have he : -x + 0.001 * x ≤ -0.999 * n * entropy (a / n) := by linarith only [hrate]
  have hex : Real.exp (-n * entropy (m / (n : ℝ))) = Real.exp (-x) := by
    rw [neg_mul]
  by_cases hhalf : 2 * m ≤ n
  · have hr : freqBinom n j ≤ 3 ^ 2 * freqBinom n m := by
      refine freqBinom_move hjm hmj hmn (by norm_num) fun k hk ↦ ?_
      have h : 2 * (k : ℝ) + 2 ≤ n := by exact_mod_cast (show 2 * k + 2 ≤ n by omega)
      linarith only [h]
    have hb : freqBinom n m ≤ 2 * Real.exp (-x) := by
      simpa only [hex, freqBinom] using frequency_weight_half_le hn hhalf
    have hz : a ^ 2 / n ≤ x := by
      calc
        _ = (n : ℝ) * (a / n) ^ 2 := by field_simp
        _ ≤ _ := (mul_le_mul_of_nonneg_left (sq_le_entropy hs) hn'.le).trans hrate
    calc
      _ ≤ (3 ^ 2 * (2 * Real.exp (-x))) * (2000 ^ 2 * Real.exp (0.001 * x)) :=
        mul_le_mul (hr.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
          (frequency_absorb_square (by positivity) hz) (sq_nonneg _) (by positivity)
      _ = (3 ^ 2 * 2 * 2000 ^ 2) * Real.exp (-x + 0.001 * x) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (by norm_num) (Real.exp_le_exp.mpr he)
        (Real.exp_pos _).le (by positivity)
  · have hr : freqBinom n j ≤ (2 * (n : ℝ)) ^ 2 * freqBinom n m := by
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      refine freqBinom_move hjm hmj hmn (by linarith) fun k hk ↦ ?_
      have h : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk.trans_le hmn
      calc
        _ ≤ 2 * (n : ℝ) := by linarith only [h]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith only [h])
    have hb : freqBinom n m ≤ (2 * (n : ℝ) + 1) * Real.exp (-x) := by
      simpa only [hex, freqBinom] using frequency_weight_le hn hmn
    have hx : (n : ℝ) / 4 ≤ x := by
      have h : (n : ℝ) < 2 * m := by exact_mod_cast lt_of_not_ge hhalf
      have ht' : 1 / 2 ≤ m / (n : ℝ) := (le_div_iff₀ hn').mpr (by linarith)
      have hi : 1 / 4 ≤ entropy (m / (n : ℝ)) := by nlinarith [sq_le_entropy ht]
      exact (show (n : ℝ) / 4 = n * (1 / 4 : ℝ) by ring).trans_le
        (mul_le_mul_of_nonneg_left hi hn'.le)
    have hz : a ^ 2 / n ≤ (n : ℝ) := by
      rw [div_le_iff₀ hn', sq]
      exact mul_self_le_mul_self (zero_le_one.trans ha) han
    calc
      _ ≤ ((2 * (n : ℝ)) ^ 2 * ((2 * n + 1) * Real.exp (-x))) * (1 + n : ℝ) ^ 2 :=
        mul_le_mul (hr.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))
          (by gcongr) (sq_nonneg _) (by positivity)
      _ = ((2 * (n : ℝ)) ^ 2 * (2 * n + 1) * (1 + n) ^ 2) * Real.exp (-x) := by ring
      _ ≤ (40000 ^ 5 * Real.exp (0.001 * x)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (frequency_absorb hn'.le hx) (Real.exp_pos _).le
      _ = 40000 ^ 5 * Real.exp (-x + 0.001 * x) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

end Magnetization
