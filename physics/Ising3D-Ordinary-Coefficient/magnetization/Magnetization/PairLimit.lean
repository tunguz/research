import Magnetization.Limits
import Magnetization.PairPrefixes
import Magnetization.PairVariance
import Magnetization.PairRatios

/-!
# Uniform convergence passes from ordinary entries to Bernstein entries

Section 2, Proposition 2.2. The finite sampling, eventual quantifiers and
continuity assumptions are explicit. The variance bound `m/4` for the number
of empty pairs gives the two-sided concentration estimate in the paper.
-/

open Finset Filter
noncomputable section
namespace Magnetization.Pairs

/-- Forgetting the rank of the marked subset, distributed binomially, recovers
the negative-binomial mass at every attainable finite stopping index.
For `0 ≤ p ≤ 1` this is the unconditional law of the independent marking
experiment. The equality holds for all real `p` as a polynomial identity. -/
theorem binomial_mixture (n k : ℕ) (hn : 0 < n) (hk : k ≤ 2*n) (p : ℝ) :
    (∑ j ∈ range (6*n+1), ((6*n).choose j : ℝ) * p^j * (1-p)^(6*n-j) *
      probability n j k) =
    ((n+k-1).choose k : ℝ) * (1-(1-p)^2)^n * ((1-p)^2)^k := by
  let a (l : ℕ) := if k = l then central n * multiplicity n k else 0
  have hc := central_pos n
  have hd := multiplicity_pos hn k
  have hnorm (l : ℕ) : a l / (central n * multiplicity n l) =
      if k = l then (1:ℝ) else 0 := by
    unfold a
    split_ifs with h
    · subst l
      exact div_self (by positivity)
    · exact zero_div _
  have hprob (j : ℕ) : wang n j a = probability n j k := by
    rw [wang_eq_conditionalAverage n j hn, conditionalAverage_eq n j hn]
    change ∑ l ∈ range (2*n+1), probability n j l *
        (a l / (central n * multiplicity n l)) = _
    simp [hnorm, mul_ite, mem_range, Nat.lt_succ_of_le hk]
  have he := bernstein n a p
  simp only [hprob] at he
  rw [← he]
  change (1 - (1-p)^2)^n / central n * (∑ l ∈ range (2*n+1), a l * ((1-p)^2)^l) =
    multiplicity n k * (1-(1-p)^2)^n * ((1-p)^2)^k
  simp only [a, ite_mul, zero_mul, sum_ite_eq, mem_range, Nat.lt_succ_of_le hk, ite_true]
  field_simp

private theorem tail_bound (n j m : ℕ) (hn : 0 < n) (hj : j ≤ 6*n)
    (hm : n ≤ m) (hm' : m ≤ 3*n) (t : ℝ) (ht : 0 < t)
    (P : Word (3*n) → Prop) [DecidablePred P]
    (hev : ∀ w, P w → (m:ℝ)*t ≤ |(empties m w : ℝ) - m * emptyMean n j|) :
    (∑ w ∈ markings n j, if P w then (1:ℝ) else 0) * ((n:ℝ) * t^2) ≤
      ((markings n j).card : ℝ) / 4 := by
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (lt_of_lt_of_le hn hm)
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ hmp
  rw [Finset.sum_mul, Finset.sum_mul]
  rw [div_mul_eq_mul_div]
  refine le_trans (Finset.sum_le_sum ?_) (variance_quarter n j m hn hj hm')
  intro w _
  split_ifs with h
  · rw [one_mul]
    calc
      _ ≤ (m*t)^2 := by
        nlinarith [mul_le_mul_of_nonneg_right hnm (show 0 ≤ (m:ℝ)*t^2 by positivity)]
      _ ≤ |(empties m w : ℝ) - m * emptyMean n j| ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hev w h) 2
      _ = _ := sq_abs _
  · simpa using sq_nonneg ((empties m w : ℝ) - m * emptyMean n j)

/-- Concentration of the stopped location, clipping the expected empty
fraction at the largest location available in `3n` pairs. -/
theorem stop_concentration (n j : ℕ) (hn : 0 < n) (hj : j ≤ 6*n) (t : ℝ) (ht : 0 < t) :
    (∑ w ∈ markings n j,
      if t < |position n w - min (emptyMean n j) (2/3)| then (1:ℝ) else 0) ≤
      ((markings n j).card : ℝ) * (1 / (2*(n:ℝ)*t^2)) := by
  let z := emptyMean n j
  let b := min z (2/3)
  have hb : 0 ≤ b := le_min (emptyMean_mem n j hn hj).1 (by norm_num)
  have hbz : b ≤ z := min_le_left _ _
  have hb2 : b ≤ 2/3 := min_le_right _ _
  have hlo :
      (∑ w ∈ markings n j, if position n w < b-t then (1:ℝ) else 0) * ((n:ℝ)*t^2)
        ≤ ((markings n j).card : ℝ) / 4 := by
    by_cases h : 0 ≤ b-t
    · obtain ⟨m, hm, hm', hv⟩ := prefix_cut n hn (b-t) ⟨h, by linarith⟩
      apply tail_bound n j m hn hj hm hm' t ht
      intro w hw
      refine le_trans ?_ (neg_le_abs _)
      have hd := (hv w).1 (le_of_lt hw)
      change (m:ℝ)*t ≤ -((empties m w : ℝ) - m * z)
      nlinarith [mul_le_mul_of_nonneg_left hbz (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    · have hno (w : Word (3*n)) : ¬position n w < b-t :=
        not_lt.mpr ((lt_of_not_ge h).le.trans (position_mem n w hn).1)
      simp [hno]
      positivity
  have hhi :
      (∑ w ∈ markings n j, if b+t < position n w then (1:ℝ) else 0) * ((n:ℝ)*t^2)
        ≤ ((markings n j).card : ℝ) / 4 := by
    by_cases h : b+t < 2/3
    · obtain ⟨m, hm, hm', hv⟩ := prefix_cut n hn (b+t) ⟨by linarith, h⟩
      have he : b = z := by
        by_contra hne
        have : b = 2/3 := (min_choice z (2/3)).resolve_left hne
        linarith
      apply tail_bound n j m hn hj hm hm' t ht
      intro w hw
      refine le_trans ?_ (le_abs_self _)
      have hd := (hv w).2 hw
      rw [he] at hd
      change (m:ℝ)*t ≤ (empties m w : ℝ) - m * z
      nlinarith
    · have hno (w : Word (3*n)) : ¬b+t < position n w :=
        not_lt.mpr ((position_mem n w hn).2.trans (le_of_not_gt h))
      simp [hno]
      positivity
  have hs (x : ℝ) : (if t < |x-b| then (1:ℝ) else 0) =
      (if x < b-t then 1 else 0) + (if b+t < x then 1 else 0) := by
    simp only [lt_abs]
    split_ifs <;> grind
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  simp only [show min (emptyMean n j) (2/3) = b from rfl, hs, sum_add_distrib, add_mul]
  linarith

private theorem rank_mem (n j : ℕ) (hn : 0 < n) (hj : j ≤ 6*n) :
    (1 - j/(6*(n:ℝ)))^2 ∈ Set.Icc (0:ℝ) 1 := by
  have h : (j:ℝ)/(6*n) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
  constructor
  · positivity
  · have h0 : 0 ≤ (j:ℝ)/(6*n) := by positivity
    nlinarith

/-- Proposition 2.2. For continuous `F` vanishing on `[2/3,1]`, uniform
convergence of the ordinary entries at the moving nodes implies uniform
convergence of the degree-`6n` Bernstein entries at their own nodes. -/
theorem wang_limit (a : ℕ → ℕ → ℝ) (F : ℝ → ℝ)
    (hc : ContinuousOn F (Set.Icc 0 1))
    (hz : ∀ x ∈ Set.Icc (2/3:ℝ) 1, F x = 0)
    (hB : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |a n k / (((Nat.choose (2*n) n : ℝ) / 2) * (Nat.choose (n+k-1) k : ℝ)) -
        F ((k:ℝ)/(n+k))| ≤ ε) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ j ≤ 6*n,
      |wang n j (a n) - F ((1 - j/(6*(n:ℝ)))^2)| < ε := by
  intro ε hε
  obtain ⟨t, ht, hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/5) (by positivity)
  simp only [Real.dist_eq] at hu
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  simp only [Real.norm_eq_abs] at hC
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 ⟨le_rfl, zero_le_one⟩)
  have h₁ : ∀ᶠ n : ℕ in atTop, 1 / (n:ℝ) ≤ t :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually (ge_mem_nhds ht)
  have h₂ : ∀ᶠ n : ℕ in atTop, 2*C * (1 / (2*(n:ℝ)*t^2)) ≤ ε/5 := by
    have hl := tendsto_one_div_atTop_nhds_zero_nat.const_mul (C / t^2)
    rw [mul_zero] at hl
    filter_upwards [hl.eventually (ge_mem_nhds (show (0:ℝ) < ε/5 by positivity)),
      eventually_gt_atTop 0] with n hv hn
    calc
      _ = C / t^2 * (1 / (n:ℝ)) := by field_simp
      _ ≤ _ := hv
  filter_upwards [eventually_gt_atTop 0, hB (ε/5) (by positivity), h₁, h₂]
    with n hn he he' he'' j hj
  let z := emptyMean n j
  let b := min z (2/3)
  let y := (1 - j/(6*(n:ℝ)))^2
  let B (k : ℕ) := a n k / (((Nat.choose (2*n) n : ℝ)/2) * (Nat.choose (n+k-1) k : ℝ))
  let f (w : Word (3*n)) := (stop n w).elim 0 B
  let I (w : Word (3*n)) : ℝ := if t < |position n w - b| then 1 else 0
  have hzm : z ∈ Set.Icc (0:ℝ) 1 := emptyMean_mem n j hn hj
  have hbm : b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min hzm.1 (by norm_num), (min_le_left _ _).trans hzm.2⟩
  have hFb : F b = F z := by
    rcases le_total z (2/3) with h | h
    · rw [show b = z from min_eq_left h]
    · rw [show b = 2/3 from min_eq_right h, hz z ⟨h,hzm.2⟩,
        hz (2/3) ⟨le_rfl, by norm_num⟩]
  have hby : |F b - F y| ≤ ε/5 := by
    rw [hFb]
    exact hu _ hzm _ (rank_mem n j hn hj) ((emptyMean_error n j hn hj).trans he')
  have hpoint (w : Word (3*n)) : |f w - F y| ≤ 3*(ε/5) + 2*C * I w := by
    have hw := position_mem n w hn
    have hw' : position n w ∈ Set.Icc (0:ℝ) 1 := ⟨hw.1, by linarith [hw.2]⟩
    have hfe : |f w - F (position n w)| ≤ ε/5 := by
      unfold f position
      cases stop n w with
      | none =>
        change |(0:ℝ) - F (2/3)| ≤ ε/5
        rw [hz _ ⟨le_rfl, by norm_num⟩, sub_zero, abs_zero]
        positivity
      | some k => exact he k
    have hmid : |F (position n w) - F b| ≤ ε/5 + 2*C * I w := by
      unfold I
      split_ifs with h
      · linarith [abs_sub (F (position n w)) (F b), hC _ hw', hC _ hbm]
      · simpa using hu _ hw' _ hbm (le_of_not_gt h)
    linarith [abs_sub_le (f w) (F (position n w)) (F y),
      abs_sub_le (F (position n w)) (F b) (F y)]
  let s := markings n j
  have hs : 0 < (s.card:ℝ) := by
    unfold s
    rw [markings_card]
    exact Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hsum : (∑ w ∈ s, I w) ≤ (s.card:ℝ) * (1 / (2*(n:ℝ)*t^2)) :=
    stop_concentration n j hn hj t ht
  rw [wang_eq_conditionalAverage n j hn]
  change |(∑ w ∈ s, f w) / (s.card:ℝ) - F y| < ε
  rw [div_sub' hs.ne', abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  have hconst : (s.card:ℝ) * F y = ∑ _w ∈ s, F y := by simp
  rw [hconst, ← sum_sub_distrib]
  calc
    _ ≤ ∑ w ∈ s, |f w - F y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ s, (3*(ε/5) + 2*C * I w) := sum_le_sum (fun w _ ↦ hpoint w)
    _ = (s.card:ℝ) * (3*(ε/5)) + 2*C * (∑ w ∈ s, I w) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ (s.card:ℝ) * (3*(ε/5)) + (s.card:ℝ) * (ε/5) := by
      have hs₁ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*C by positivity)
      have hs₂ := mul_le_mul_of_nonneg_left he'' hs.le
      linarith only [hs₁, hs₂]
    _ < _ := by nlinarith

end Magnetization.Pairs

namespace Magnetization

/-- Consequence of the uniform ordinary-coefficient estimate for Wang's ranks. -/
theorem UniformEstimate.wang (h : UniformEstimate)
    (hc : ContinuousOn M (Set.Icc 0 1))
    (hz : ∀ x ∈ Set.Icc (2/3:ℝ) 1, M x = 0) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ j ≤ 6*n,
      |Pairs.wang n j (ordinary n) - M ((1 - j/(6*(n:ℝ)))^2)| < ε := by
  apply Pairs.wang_limit ordinary M hc hz
  intro ε hε
  obtain ⟨B, _, hb⟩ := h.grid
  have ht : Tendsto (fun n => B * rate n) atTop (nhds 0) := by
    simpa using tendsto_rate.const_mul B
  filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds hε)] with n hn he k
  exact (hb n hn k).trans he

end Magnetization
