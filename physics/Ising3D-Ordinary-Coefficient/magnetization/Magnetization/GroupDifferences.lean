import Magnetization.CutoffDifferences
import Magnetization.ShiftBinomial

/-!
# Summed second differences of the frequency coefficients

We use the product rule for the forward second difference. The support
only grows by two indices, including at the upper end of the row where
the binomial recurrence still holds. The two leading padded entries
are treated directly to account for the initial group.
-/

open Finset
noncomputable section
namespace Magnetization

private lemma norm_product_diff₂ {x y z u v w : ℝ} (hu : 0 ≤ u) (hz : |z| ≤ 1) :
    |z * w - 2 * y * v + x * u| ≤
      |w - 2 * v + u| + 2 * |z - y| * |v - u| + |z - 2 * y + x| * u := by
  rw [show z * w - 2 * y * v + x * u =
    z * (w - 2 * v + u) + 2 * (z - y) * (v - u) + (z - 2 * y + x) * u by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hz) le_rfl
  · rw [abs_mul, abs_of_nonneg hu]

private lemma scale_diff_le {j a n : ℝ} (hj : j ≤ 2 * a) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (2 * j + 1) / n ≤ 5 * (1 + a ^ 2 / n) ^ 2 / a := by
  have ha' := zero_lt_one.trans_le ha
  have hn' := zero_lt_one.trans_le hn
  have hB : a ^ 2 / n ≤ (1 + a ^ 2 / n) ^ 2 := by nlinarith [sq_nonneg (a ^ 2 / n)]
  calc
    _ ≤ (5 * a) / n := div_le_div_of_nonneg_right (by linarith) hn'.le
    _ = 5 * (a ^ 2 / n) / a := by field_simp
    _ ≤ _ := by gcongr

private lemma scale_diff₂_le {j a n : ℝ} (hj : j ≤ 2 * a) (hj' : 0 ≤ j)
    (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ((2 * j + 3) ^ 2 + 2 * n + 1) / n ^ 2 ≤ 52 * (1 + a ^ 2 / n) ^ 2 / a ^ 2 := by
  have ha' := zero_lt_one.trans_le ha
  have hn' := zero_lt_one.trans_le hn
  have hk : (2 * j + 3) ^ 2 ≤ (7 * a) ^ 2 := by gcongr; linarith
  calc
    _ ≤ (49 * a ^ 2 + 3 * n) / n ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (49 * (a ^ 2 / n) ^ 2 + 3 * (a ^ 2 / n)) / a ^ 2 := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hq : 0 ≤ a ^ 2 / n := by positivity
      nlinarith [sq_nonneg (a ^ 2 / n)]

private lemma groupCoeff_diff₂_le {n i j : ℕ} {C : ℝ} (hn : 0 < n) (hC : 0 < C)
    (hj : (j : ℝ) ≤ 2 * 1.001 ^ i)
    (hg : |groupWindow i (j + 2) - groupWindow i (j + 1)| ≤ C / 1.001 ^ i)
    (hg₂ : |groupWindow i (j + 2) - 2 * groupWindow i (j + 1) + groupWindow i j| ≤
      C / (1.001 ^ i) ^ 2) :
    let a := (1.001 : ℝ) ^ i
    |groupCoeff n i (j + 2) - 2 * groupCoeff n i (j + 1) + groupCoeff n i j| ≤
      (52 + 11 * C) / a ^ 2 * (freqBinom n j * (1 + a ^ 2 / n) ^ 2) := by
  intro a
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha' := zero_lt_one.trans_le ha
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let B := (1 + a ^ 2 / n) ^ 2
  have hb : 1 ≤ B := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hb' := zero_lt_one.trans_le hb
  have hf := freqBinom_nonneg n j
  have hh := (freqBinom_diff (j := j) hn).trans
    (mul_le_mul_of_nonneg_left (scale_diff_le hj ha hn') hf)
  have hh₂ := (freqBinom_diff₂ (j := j) hn).trans
    (mul_le_mul_of_nonneg_left (scale_diff₂_le hj (Nat.cast_nonneg j) ha hn') hf)
  have hwin : |groupWindow i (j + 2)| ≤ 1 := by
    rw [abs_of_nonneg (groupWindow_mem _ _).1]
    exact (groupWindow_mem _ _).2
  have ht := norm_product_diff₂ (x := groupWindow i j) (y := groupWindow i (j + 1))
    (w := freqBinom n (j + 2)) (v := freqBinom n (j + 1)) hf hwin
  rw [mul_assoc 2] at ht
  refine ht.trans ?_
  calc
    _ ≤ freqBinom n j * (52 * B / a ^ 2) +
        2 * (C / a) * (freqBinom n j * (5 * B / a)) + C / a ^ 2 * freqBinom n j :=
      add_le_add (add_le_add hh₂ (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num))
        hh (abs_nonneg _) (by positivity))) (mul_le_mul_of_nonneg_right hg₂ hf)
    _ ≤ freqBinom n j * (52 * B / a ^ 2) +
        2 * (C / a) * (freqBinom n j * (5 * B / a)) + C / a ^ 2 * freqBinom n j * B :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hb)
    _ = (52 + 11 * C) / a ^ 2 * (freqBinom n j * B) := by ring

private lemma groupSeq_support {n i k : ℕ} (h : groupSeq n i k ≠ 0) :
    (1.001 : ℝ)^i + 1 ≤ k ∧ (k : ℝ) ≤ 2 * 1.001^i + 1 := by
  by_cases hk : 2 ≤ k
  · rw [groupSeq, ite_eq_left hk, groupCoeff] at h
    have hs := groupWindow_support (by omega : 1 ≤ k - 1) (left_ne_zero_of_mul h)
    have hl := hs.1
    have hu := hs.2
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hl hu
    have hp : 0 < (1.001 : ℝ)^i := by positivity
    constructor <;> linarith
  · exact (h (by simp [groupSeq, hk])).elim

private def d₂ (n i j : ℕ) : ℝ :=
  groupSeq n i (j + 2) - 2 * groupSeq n i (j + 1) + groupSeq n i j

private lemma d₂_support {n i j : ℕ} (h : d₂ n i j ≠ 0) :
    (1.001 : ℝ)^i ≤ (j : ℝ) + 1 ∧ (j : ℝ) ≤ 2 * 1.001^i + 1 := by
  obtain hk | hk | hk : groupSeq n i (j + 2) ≠ 0 ∨ groupSeq n i (j + 1) ≠ 0 ∨
      groupSeq n i j ≠ 0 := by
    by_contra! H
    exact h (by simp [d₂, H.1, H.2.1, H.2.2])
  all_goals
    have hs := groupSeq_support hk
    push_cast at hs
    constructor <;> linarith

private lemma groupSeq_abs_le {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    let a := (1.001 : ℝ)^i
    |groupSeq n i j| ≤ 24000 * a * Real.exp (-0.999 * n * entropy (a/n)) := by
  intro a
  by_cases hj : n + 1 < j
  · rw [groupSeq_zero i hj, abs_zero]
    unfold a
    positivity
  by_cases hk : 2 ≤ j
  · rw [groupSeq, ite_eq_left hk]
    exact (single_le_sum (f := fun k ↦ |groupCoeff n i k|) (fun k _ ↦ abs_nonneg _)
      (show j - 1 ∈ Icc 1 n from mem_Icc.mpr ⟨by omega, by omega⟩)).trans
      (groupCoeff_sum_le hn i)
  · simp only [groupSeq, hk, ↓reduceIte, abs_zero]
    unfold a
    positivity

private lemma d₂_small_scale {n i : ℕ} (hn : 0 < n) (ha : (1.001 : ℝ)^i ≤ 2) (j : ℕ) :
    let a := (1.001 : ℝ)^i
    |d₂ n i j| ≤ 768000 / a^2 * Real.exp (-0.999 * n * entropy (a / n)) := by
  intro a
  have ha' : 0 < a := by unfold a; positivity
  let E := Real.exp (-0.999 * n * entropy (a / n))
  have hbound : 96000 * a ≤ 768000 / a^2 := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : a ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ ha'.le ha _
    linarith only [h3]
  calc
    _ ≤ |groupSeq n i (j+2)| + |2 * groupSeq n i (j+1)| + |groupSeq n i j| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 96000 * a * E := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      unfold E a
      linarith only [groupSeq_abs_le hn i (j + 2), groupSeq_abs_le hn i (j+1),
        groupSeq_abs_le hn i j]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

private lemma d₂_large_scale {n i j : ℕ} (hj : j ≤ n+1) (ha : 2 < (1.001 : ℝ)^i)
    (h : d₂ n i j ≠ 0) :
    ∃ k : ℕ, k ≤ n ∧ (1.001 : ℝ)^i ≤ k + 2 ∧ (k : ℝ) ≤ 2 * 1.001^i ∧
      d₂ n i j = groupCoeff n i (k + 2) - 2 * groupCoeff n i (k + 1) + groupCoeff n i k := by
  have hs := d₂_support h
  have hj' : 1 < (j : ℝ) := by linarith
  have hj₀ : 1 < j := by exact_mod_cast hj'
  refine ⟨j - 1, by omega, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hj₀.le, Nat.cast_one]; linarith
  · rw [Nat.cast_sub hj₀.le, Nat.cast_one]; linarith
  · unfold d₂ groupSeq
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show j + 2 - 1 = j - 1 + 2 by omega, show j + 1 - 1 = j - 1 + 1 by omega]

/-- Second difference estimate on the entire coefficient sequence extended
by zero. The shift by one includes both differences at the left boundary. -/
theorem groupCoeff_diff_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ i : ℕ,
      let a := (1.001 : ℝ)^i
      a ≤ n →
      (∑ j ∈ range (n+2), |groupSeq n i (j+2) - 2 * groupSeq n i (j+1) + groupSeq n i j|) ≤
        C / a * Real.exp (-0.999 * n * entropy (a/n)) := by
  obtain ⟨C, hC, hg⟩ := groupWindow_diff
  obtain ⟨D, hD, hf⟩ := frequency_shift_le
  let K := max (768000 : ℝ) ((52 + 11 * C) * D)
  have hK : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 768000) (le_max_left _ _)
  refine ⟨4 * K, by positivity, ?_⟩
  intro n hn i a han
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha' := zero_lt_one.trans_le ha
  let E := Real.exp (-0.999 * n * entropy (a/n))
  have hE : 0 < E := Real.exp_pos _
  let S := (range (n+2)).filter fun j ↦ d₂ n i j ≠ 0
  have hsub : S ⊆ range (⌊2*a+1⌋₊ + 1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor
      (d₂_support (mem_filter.mp hj).2).2))
  have hcard : (S.card : ℝ) ≤ 4 * a := by
    have h := card_le_card hsub
    rw [card_range] at h
    have h' : (S.card : ℝ) ≤ (⌊2*a + 1⌋₊ : ℝ) + 1 := by exact_mod_cast h
    linarith only [h', ha, Nat.floor_le (show 0 ≤ 2*a+1 by positivity)]
  have hterm (j : ℕ) (hj : j ∈ S) : |d₂ n i j| ≤ K / a^2 * E := by
    obtain ⟨hj', hi⟩ := mem_filter.mp hj
    have hj'' := mem_range.mp hj'
    rcases le_or_gt a 2 with h | h
    · refine (d₂_small_scale hn h j).trans ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hE.le
    obtain ⟨k,hkn,hak,hka,hd⟩ := d₂_large_scale (by omega) h hi
    rw [hd]
    refine (groupCoeff_diff₂_le hn hC hka (hg i (k+1)).1 (hg i k).2).trans ?_
    calc
      _ ≤ (52 + 11 * C) / a ^ 2 * (D * E) :=
        mul_le_mul_of_nonneg_left (hf hn hkn ha han hak) (by positivity)
      _ = ((52 + 11 * C) * D) / a ^ 2 * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hE.le
  calc
    _ = ∑ j ∈ S, |d₂ n i j| := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro j hj he
      have hz : d₂ n i j = 0 := by
        by_contra h
        exact he (mem_filter.mpr ⟨hj,h⟩)
      rw [hz, abs_zero]
    _ ≤ ∑ _j ∈ S, K / a^2 * E := sum_le_sum hterm
    _ = (S.card : ℝ) * (K / a^2 * E) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 * a * (K / a^2 * E) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * K / a * E := by field_simp

end Magnetization
