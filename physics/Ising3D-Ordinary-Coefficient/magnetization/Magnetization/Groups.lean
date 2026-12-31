import Magnetization.Entropy
import Magnetization.DiskGrowth

/-!
# Geometric frequency groups

In §4 of the ordinary coefficient paper, the frequency `j = 1` is
listed separately. Here its contribution is included at scale `i = 0`.
The functions `U j` incorporate the sign and the factor two of the
activity expansion. Everything in this file applies to arbitrary
real polynomials indexed by the positive integers.
-/

open Polynomial Finset
noncomputable section
namespace Magnetization

/-- A smooth nonincreasing cutoff from one to zero on `[1, 1.001]`. -/
def groupCutoff (x : ℝ) : ℝ := Real.smoothTransition (1001 - 1000 * x)

theorem groupCutoff_smooth (m : ℕ) : ContDiff ℝ m groupCutoff := by
  unfold groupCutoff
  fun_prop

theorem groupCutoff_antitone : Antitone groupCutoff := by
  intro x y h
  exact Real.smoothTransition.monotone (by linarith)

theorem groupCutoff_one {x : ℝ} (hx : x ≤ 1) : groupCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem groupCutoff_zero {x : ℝ} (hx : 1.001 ≤ x) : groupCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The zero profile at `i = 0` makes the first difference absorb the
initial group. At positive scales this is the dilated smooth cutoff. -/
def groupProfile (i j : ℕ) : ℝ :=
  if i = 0 then 0 else groupCutoff (j / (1.001 : ℝ) ^ i)

def groupWindow (i j : ℕ) : ℝ := groupProfile (i + 1) j - groupProfile i j

/-- The `c_j` of the frequency lemma. Only terms with `1 ≤ j ≤ n` enter
the group sum. The binomial coefficient automatically vanishes for `j > n`. -/
def groupCoeff (n i j : ℕ) : ℝ :=
  groupWindow i j * (((2 * n).choose (n + j) : ℝ) / (2 * n).choose n)

/-- Pad the coefficient sequence with two leading zeros. This shift permits
two forward differences on natural indices without omitting boundary terms. -/
def groupSeq (n i j : ℕ) : ℝ := if 2 ≤ j then groupCoeff n i (j - 1) else 0

theorem groupCoeff_zero {n j : ℕ} (i : ℕ) (hj : n < j) : groupCoeff n i j = 0 := by
  simp [groupCoeff, Nat.choose_eq_zero_of_lt (show 2 * n < n + j by omega)]

theorem groupSeq_zero {n j : ℕ} (i : ℕ) (hj : n + 1 < j) : groupSeq n i j = 0 := by
  simp [groupSeq, groupCoeff_zero i (show n < j - 1 by omega)]

def frequencyGroup (U : ℕ → ℝ[X]) (n i : ℕ) : ℝ[X] :=
  ∑ j ∈ Icc 1 n, groupCoeff n i j • U j

theorem groupWindow_mem (i j : ℕ) : groupWindow i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold groupWindow groupProfile
  rw [ite_eq_right (Nat.succ_ne_zero i)]
  split
  · rw [sub_zero]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · refine ⟨sub_nonneg.mpr (groupCutoff_antitone ?_),
      (sub_le_self _ (Real.smoothTransition.nonneg _)).trans
        (Real.smoothTransition.le_one _)⟩
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ i))

/-- Including the endpoint at `i = 0` gives one common support estimate. -/
theorem groupWindow_support {i j : ℕ} (hj : 1 ≤ j) (hg : groupWindow i j ≠ 0) :
    (j : ℝ) ∈ Set.Ico ((1.001 : ℝ) ^ i) (1.001 ^ 2 * 1.001 ^ i) := by
  have hpow : (1.001 : ℝ) ^ i ≤ 1.001 ^ (i + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hle : groupProfile i j ≤ groupProfile (i + 1) j :=
    sub_nonneg.mp (groupWindow_mem i j).1
  constructor
  · by_cases hi : i = 0
    · subst i
      rw [pow_zero]
      exact_mod_cast hj
    by_contra! h
    have h₁ := groupCutoff_one ((div_le_one (by positivity)).mpr h.le)
    have h₂ := groupCutoff_one ((div_le_one (by positivity)).mpr (h.le.trans hpow))
    apply hg
    simp [groupWindow, groupProfile, hi, h₁, h₂]
  · by_contra! h
    have h₁ : 1.001 ≤ (j : ℝ) / 1.001 ^ (i + 1) := by
      rw [le_div_iff₀ (by positivity), pow_succ]
      linarith only [h]
    have h₂ : groupProfile (i + 1) j = 0 := by
      simp [groupProfile, groupCutoff_zero h₁]
    have h₀ : 0 ≤ groupProfile i j := by
      unfold groupProfile
      split
      · exact le_rfl
      · exact Real.smoothTransition.nonneg _
    exact hg (sub_eq_zero.mpr (le_antisymm (h₂.le.trans h₀) hle))

theorem exists_group_count {n : ℕ} (hn : 0 < n) :
    ∃ N : ℕ, 0 < N ∧ (n : ℝ) ≤ 1.001 ^ N ∧
      ∀ i ∈ range N, (1.001 : ℝ) ^ i ≤ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hn' (show (1 : ℝ) < 1.001 by norm_num)
  refine ⟨k + 1, Nat.succ_pos _, hk'.le, fun i hi ↦ ?_⟩
  exact (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hi))).trans hk

/-- The windows sum exactly to one at every retained positive frequency. -/
theorem groupWindow_sum {N j : ℕ} (hN : 0 < N) (h : (j : ℝ) ≤ 1.001 ^ N) :
    (∑ i ∈ range N, groupWindow i j) = 1 := by
  unfold groupWindow
  rw [sum_range_sub (fun i ↦ groupProfile i j)]
  simp [groupProfile, hN.ne', groupCutoff_one ((div_le_one (by positivity)).mpr h)]

/-- The polynomial identity is exact and uses no analytic estimates. -/
theorem frequencyGroup_sum (U : ℕ → ℝ[X]) {n N : ℕ} (hN : 0 < N)
    (h : (n : ℝ) ≤ 1.001 ^ N) :
    (∑ i ∈ range N, frequencyGroup U n i) =
      ∑ j ∈ Icc 1 n, (((2 * n).choose (n + j) : ℝ) / (2 * n).choose n) • U j := by
  unfold frequencyGroup
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hj).2
  unfold groupCoeff
  rw [← sum_smul, ← sum_mul, groupWindow_sum hN (hj'.trans h), one_mul]

/-- The bound `∑ |c_j| ≤ C a E_a` in the frequency block lemma, with a
single explicit constant for all scales, even when the group is empty. -/
theorem groupCoeff_sum_le {n : ℕ} (hn : 0 < n) (i : ℕ) :
    let a := (1.001 : ℝ) ^ i
    (∑ j ∈ Icc 1 n, |groupCoeff n i j|) ≤
      24000 * a * Real.exp (-0.999 * n * entropy (a / n)) := by
  intro a
  let E := Real.exp (-0.999 * n * entropy (a / n))
  let S := (Icc 1 n).filter fun j ↦ groupWindow i j ≠ 0
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have sub : S ⊆ range (⌊1.001 ^ 2 * a⌋₊ + 1) := by
    intro j hj
    obtain ⟨hj', hg⟩ := mem_filter.mp hj
    exact mem_range.mpr (Nat.lt_succ_iff.mpr
      (Nat.le_floor (groupWindow_support (mem_Icc.mp hj').1 hg).2.le))
  have hcard : (S.card : ℝ) ≤ 3 * a := by
    have hc := card_le_card sub
    rw [card_range] at hc
    have hc' : (S.card : ℝ) ≤ (⌊1.001 ^ 2 * a⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith only [hc', ha, Nat.floor_le (show 0 ≤ 1.001 ^ 2 * a by positivity)]
  have hterm (j : ℕ) (hj : j ∈ S) : |groupCoeff n i j| ≤ 8000 * E := by
    obtain ⟨hj', hg⟩ := mem_filter.mp hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj'
    have hs := (groupWindow_support hj₁ hg).1
    rw [groupCoeff, abs_mul, abs_of_nonneg (groupWindow_mem i j).1,
      abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (groupWindow_mem i j).2).trans
      (frequency_weight_block_le hn hj₂ ⟨by positivity, hs⟩)
  calc
    _ = ∑ j ∈ S, |groupCoeff n i j| := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro j hj he
      have hg : groupWindow i j = 0 := by
        by_contra h
        exact he (mem_filter.mpr ⟨hj, h⟩)
      simp [groupCoeff, hg]
    _ ≤ ∑ _j ∈ S, 8000 * E := sum_le_sum hterm
    _ = (S.card : ℝ) * (8000 * E) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * a * (8000 * E) := mul_le_mul_of_nonneg_right hcard (by unfold E; positivity)
    _ = _ := by unfold E; ring


/-- The termwise complex bound before the interpolation argument.
Only the individual frequency estimates and the coefficient mass enter. -/
theorem frequencyGroup_growth {U : ℕ → ℝ[X]} {n : ℕ} (hn : 0 < n) (i : ℕ)
    {Y : ℂ} (hY : ‖Y‖ < 1)
    (hU : ∀ j ∈ Icc 1 n, ‖aeval Y (U j)‖ ≤ 2 * Real.exp (0.99 * j * diskGrowth Y)) :
    let a := (1.001 : ℝ) ^ i
    ‖aeval Y (frequencyGroup U n i)‖ ≤
      48000 * a * Real.exp (-0.999 * n * entropy (a / n)) *
        Real.exp (0.99 * 1.001 ^ 2 * a * diskGrowth Y) := by
  intro a
  have hG : 0 ≤ diskGrowth Y := mul_nonneg (by norm_num)
    (Real.arcosh_nonneg (Real.one_le_sqrt.mpr (one_le_disk_ratio hY)))
  let B := Real.exp (0.99 * 1.001 ^ 2 * a * diskGrowth Y)
  have hterm (j : ℕ) (hj : j ∈ Icc 1 n) :
      ‖aeval Y (groupCoeff n i j • U j)‖ ≤ |groupCoeff n i j| * (2 * B) := by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    by_cases hg : groupWindow i j = 0
    · simp [groupCoeff, hg]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (hU j hj).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hs : (j : ℝ) ≤ 1.001 ^ 2 * a := (groupWindow_support (mem_Icc.mp hj).1 hg).2.le
    exact mul_le_mul_of_nonneg_right (by linarith only [hs]) hG
  rw [frequencyGroup, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (groupCoeff_sum_le hn i)
    (show 0 ≤ 2 * B by unfold B; positivity)).trans ?_
  unfold B a
  exact le_of_eq (by ring)

/-- Using the field lower bound puts the termwise growth estimate in
the common normalization of the real-axis and strip bounds. -/
theorem frequencyGroup_growth_scaled {U : ℕ → ℝ[X]} {n : ℕ} (hn : 0 < n) (i : ℕ)
    {Y : ℂ} (hY : ‖Y‖ < 1)
    (hU : ∀ j ∈ Icc 1 n, ‖aeval Y (U j)‖ ≤ 2 * Real.exp (0.99 * j * diskGrowth Y))
    {c s Δ C : ℝ} (hs : 0 < s) (hc : 0 < c) (hΔ : c / s ≤ Δ) (hC : 48000 / c ≤ C) :
    let a := (1.001 : ℝ) ^ i
    ‖aeval Y (frequencyGroup U n i)‖ ≤
      (C * Real.exp (-0.999 * n * entropy (a / n)) * max (a / s) (s / a) * Δ) *
        a ^ 2 * Real.exp (0.99 * 1.001 ^ 2 * a * diskGrowth Y) := by
  intro a
  have ha : 0 < a := by unfold a; positivity
  have hC' := (show 0 < 48000 / c by positivity).trans_le hC
  have hd := (div_pos hc hs).trans_le hΔ
  let E := Real.exp (-0.999 * n * entropy (a / n))
  have he : 0 < E := Real.exp_pos _
  refine (frequencyGroup_growth hn i hY hU).trans (mul_le_mul_of_nonneg_right ?_
    (Real.exp_pos _).le)
  calc
    (48000 : ℝ) * a * E ≤ C * c * a * E := by gcongr; exact (div_le_iff₀ hc).mp hC
    _ = C * E * (s / a) * (c / s) * a ^ 2 := by field_simp
    _ ≤ C * E * max (a / s) (s / a) * Δ * a ^ 2 := by
      gcongr
      exact le_max_right _ _

end Magnetization
