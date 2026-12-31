import Magnetization.Groups

/-!
# Differences of smooth frequency cutoffs

The first and second derivatives of the cutoff vanish off its compact
transition interval. Applying the mean value bound to the cutoff and
its translated difference yields the scale factors in Section 4.
-/

noncomputable section
namespace Magnetization

section WindowDifferences
open Filter Topology

private lemma groupCutoff_deriv_support : HasCompactSupport (deriv groupCutoff) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (1 : ℝ)) (b := 1.001)) ?_
  intro x hx
  change deriv groupCutoff x ≠ 0 at hx
  constructor
  · by_contra! h
    have he : groupCutoff =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact groupCutoff_one hy.le
    exact hx (he.deriv_eq.trans (deriv_const x 1))
  · by_contra! h
    have he : groupCutoff =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [lt_mem_nhds h] with y hy
      exact groupCutoff_zero hy.le
    exact hx (he.deriv_eq.trans (deriv_const x 0))

private lemma groupCutoff_derivative_bounds :
    ∃ C : ℝ, 0 < C ∧ (∀ x, ‖deriv groupCutoff x‖ ≤ C) ∧
      (∀ x, ‖deriv (deriv groupCutoff) x‖ ≤ C) := by
  have hc : ContDiff ℝ 2 groupCutoff := groupCutoff_smooth 2
  have hc' : ContDiff ℝ 1 (deriv groupCutoff) := hc.deriv'
  have hs := groupCutoff_deriv_support
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc'.continuous
  obtain ⟨C, hC⟩ := hs.deriv.exists_bound_of_continuous hc'.continuous_deriv_one
  refine ⟨max 1 (max B C), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · exact fun x => (hB x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun x => (hC x).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma group_increment_bound {f : ℝ → ℝ} {C : ℝ} (hd : Differentiable ℝ f)
    (hb : ∀ t, ‖deriv f t‖ ≤ C) (x h : ℝ) : ‖f (x + h) - f x‖ ≤ C * ‖h‖ := by
  simpa only [add_sub_cancel_left] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hd t) (fun t _ => hb t) (Set.mem_univ x) (Set.mem_univ (x + h))

private lemma groupCutoff_steps :
    ∃ C : ℝ, 0 < C ∧ ∀ x h : ℝ, 0 < h →
      |groupCutoff (x + h) - groupCutoff x| ≤ C * h ∧
      |groupCutoff (x + h + h) - 2 * groupCutoff (x + h) + groupCutoff x| ≤ C * h ^ 2 := by
  obtain ⟨C, hC, h₁, h₂⟩ := groupCutoff_derivative_bounds
  have hc : ContDiff ℝ 2 groupCutoff := groupCutoff_smooth 2
  have hd := hc.differentiable (by norm_num)
  have hd' := hc.differentiable_deriv_two
  refine ⟨C, hC, fun x h hh => ⟨?_, ?_⟩⟩
  · simpa only [Real.norm_eq_abs, abs_of_pos hh] using group_increment_bound hd h₁ x h
  · let g (t : ℝ) := groupCutoff (t + h) - groupCutoff t
    have hg (t : ℝ) : HasDerivAt g (deriv groupCutoff (t + h) - deriv groupCutoff t) t :=
      (HasDerivAt.comp_add_const t h (hd (t + h)).hasDerivAt).sub (hd t).hasDerivAt
    have hb (t : ℝ) : ‖deriv g t‖ ≤ C * ‖h‖ := by
      rw [(hg t).deriv]
      exact group_increment_bound hd' h₂ t h
    have H := group_increment_bound (fun t => (hg t).differentiableAt) hb x h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, mul_assoc, ← pow_two] at H
    rw [show groupCutoff (x + h + h) - 2 * groupCutoff (x + h) + groupCutoff x =
        g (x + h) - g x by unfold g; ring]
    exact H

private lemma groupProfile_differences :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ,
      let a := (1.001 : ℝ) ^ i
      |groupProfile i (j + 1) - groupProfile i j| ≤ C / a ∧
      |groupProfile i (j + 2) - 2 * groupProfile i (j + 1) + groupProfile i j| ≤ C / a ^ 2 := by
  obtain ⟨C, hC, hstep⟩ := groupCutoff_steps
  refine ⟨C, hC, ?_⟩
  intro i j a
  have ha : 0 < a := by unfold a; positivity
  by_cases hi : i = 0
  · simp [groupProfile, hi]
    constructor <;> positivity
  have H := hstep (j / a) (1 / a) (by positivity)
  simp only [groupProfile, ite_eq_right hi, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show (j : ℝ) / a + 1 / a + 1 / a = (j + 2) / a by ring,
    ← add_div, mul_one_div, div_pow, one_pow, mul_one_div] at H
  exact H

/-- Uniform first and second differences of the geometric frequency windows.
A second application of the mean value bound controls the translated difference. -/
theorem groupWindow_diff :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ,
      let a := (1.001 : ℝ) ^ i
      |groupWindow i (j + 1) - groupWindow i j| ≤ C / a ∧
      |groupWindow i (j + 2) - 2 * groupWindow i (j + 1) + groupWindow i j| ≤ C / a ^ 2 := by
  obtain ⟨C, hC, hb⟩ := groupProfile_differences
  refine ⟨C + C, by positivity, ?_⟩
  intro i j a
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ (1.001 : ℝ) ^ (i + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
  obtain ⟨h₁, h₂⟩ := hb i j
  obtain ⟨h₁', h₂'⟩ := hb (i + 1) j
  constructor
  · rw [show groupWindow i (j + 1) - groupWindow i j =
        (groupProfile (i + 1) (j + 1) - groupProfile (i + 1) j) -
          (groupProfile i (j + 1) - groupProfile i j) by unfold groupWindow; ring, add_div]
    exact (abs_sub _ _).trans (add_le_add
      (h₁'.trans (div_le_div_of_nonneg_left hC.le ha ha')) h₁)
  · rw [show groupWindow i (j + 2) - 2 * groupWindow i (j + 1) + groupWindow i j =
        (groupProfile (i + 1) (j + 2) - 2 * groupProfile (i + 1) (j + 1) + groupProfile (i + 1) j) -
          (groupProfile i (j + 2) - 2 * groupProfile i (j + 1) + groupProfile i j)
          by unfold groupWindow; ring, add_div]
    exact (abs_sub _ _).trans (add_le_add
      (h₂'.trans (div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ ha.le ha' 2))) h₂)

end WindowDifferences

end Magnetization
