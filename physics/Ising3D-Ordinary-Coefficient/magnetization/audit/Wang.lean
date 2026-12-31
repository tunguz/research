import Magnetization.Results

/-! Section 1.1. Extend the uniform rank estimate to all real parameters in [0,1]. -/

open Filter Magnetization

namespace PaperAudit

/-- The Bernstein row sampled at the lower rank converges uniformly, including both endpoints. -/
theorem wang_floor_limit :
    TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ) ↦ Pairs.wang n ⌊6 * (n : ℝ) * p⌋₊ (ordinary n))
      (fun p ↦ M ((1-p)^2)) atTop (Set.Icc (0:ℝ) 1) := by
  have hc : ContinuousOn (fun p : ℝ ↦ M ((1-p)^2)) (Set.Icc 0 1) := by
    refine continuous_spontaneous.comp
      (show ContinuousOn (fun p : ℝ ↦ (1-p)^2) (Set.Icc 0 1) by fun_prop) ?_
    intro p hp
    exact ⟨sq_nonneg _, by nlinarith [hp.1, hp.2]⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop 0, wang_limit (ε/2) (by positivity),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (ge_mem_nhds hδ)]
    with n hn hw he p hp
  let j := ⌊6 * (n : ℝ) * p⌋₊
  let q := (j : ℝ) / (6*n)
  have hd : 0 < 6 * (n : ℝ) := by positivity
  have hj : (j : ℝ) ≤ 6 * (n : ℝ) * p := Nat.floor_le (mul_nonneg hd.le hp.1)
  have hj' : j ≤ 6*n := by
    exact_mod_cast hj.trans (mul_le_of_le_one_right hd.le hp.2)
  have hqp : q ≤ p := (div_le_iff₀ hd).mpr (by linarith)
  have hq : q ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold q; positivity, hqp.trans hp.2⟩
  have hdist : dist p q ≤ δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqp)]
    have hf : 6 * (n : ℝ) * p < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    refine le_trans ?_ he
    unfold q
    field_simp
    linarith
  refine (dist_triangle _ (M ((1-q)^2)) _).trans_lt ?_
  have h := hu p hp q hq hdist
  have h' := hw j hj'
  rw [dist_comm (M ((1-q)^2)), Real.dist_eq _ (M ((1-q)^2))]
  exact lt_of_lt_of_le (add_lt_add_of_le_of_lt h h') (by linarith)

end PaperAudit

#print axioms PaperAudit.wang_floor_limit
