import Magnetization.Uniform

/-!
# Continuity of spontaneous magnetization and limits at moving columns

The quantitative field estimate and the bound for the whole polynomial
give uniform convergence on the closed temperature interval. Its limit
is continuous even though the individual selected entries are step
functions. This supplies the continuity input for moving-node limits.
-/

open Filter Topology

namespace Magnetization

theorem rows_tendsto_uniformly
    (hR : ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(row n).eval y - M y| ≤ 8 * response (1 / Real.sqrt n))
    (hf : FieldEstimate) :
    TendstoUniformlyOn (fun n y ↦ (row n).eval y) M atTop (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨D, hD, hfield⟩ := hf
  have ht : Tendsto (fun n ↦ (8 * D) * rate n) atTop (𝓝 0) := by
    simpa using tendsto_rate.const_mul (8 * D)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hn he y hy
  rw [dist_comm, Real.dist_eq]
  have hb := (hfield _ (field_mem hn)).trans
    (mul_le_mul_of_nonneg_left (fieldRate_le_rate hn) hD.le)
  refine (hR n hn y hy).trans_lt (lt_of_le_of_lt ?_ he)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem continuous_of_row_bound
    (hR : ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(row n).eval y - M y| ≤ 8 * response (1 / Real.sqrt n))
    (hf : FieldEstimate) : ContinuousOn M (Set.Icc (0 : ℝ) 1) :=
  (rows_tendsto_uniformly hR hf).continuousOn
    (Eventually.of_forall fun n ↦ (row n).continuous.continuousOn).frequently

/-- Every sequence of nodes that converges gives the corresponding value,
including a sequence approaching the critical point from either side. -/
theorem moving_of_row_bound
    (hR : ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(row n).eval y - M y| ≤ 8 * response (1 / Real.sqrt n))
    (hf : FieldEstimate) (h : UniformEstimate) {k : ℕ → ℕ} {y : ℝ}
    (hy : Tendsto (fun n ↦ node n (k n)) atTop (𝓝 y)) :
    Tendsto (fun n ↦ entry n (k n)) atTop (𝓝 (M y)) := by
  have hy' : y ∈ Set.Icc (0 : ℝ) 1 := by
    refine isClosed_Icc.mem_of_tendsto hy ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Set.Ico_subset_Icc_self (node_mem hn _)
  exact h.moving (continuous_of_row_bound hR hf y hy') hy

end Magnetization
