import Magnetization.Model
import Magnetization.Rate

/-! Uniformity is expressed by constants chosen before the two indices. -/
open IsingGalois Filter Topology
noncomputable section
namespace Magnetization

/-- Both inequalities of the main theorem, pointwise with common constants. -/
def UniformEstimate : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, 0 < n →
    (∀ y ∈ Set.Ico (0:ℝ) 1, |entry n (column n y) - M y| ≤ A * response (1 / Real.sqrt n)) ∧
    A * response (1 / Real.sqrt n) ≤ B * rate n

theorem UniformEstimate.grid (h : UniformEstimate) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n →
      ∀ k : ℕ, |entry n k - M (node n k)| ≤ B * rate n := by
  obtain ⟨A,B,_,hB,h⟩ := h
  refine ⟨B,hB,fun n hn k => ?_⟩
  have he := (h n hn).1 _ (node_mem hn k)
  rw [column_node hn] at he
  exact he.trans (h n hn).2

theorem UniformEstimate.sup_bound (h : UniformEstimate) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, 0 < n →
      sSup ((fun y => |entry n (column n y) - M y|) '' Set.Ico (0:ℝ) 1)
        ≤ A * response (1 / Real.sqrt n) ∧
      A * response (1 / Real.sqrt n) ≤ B * rate n := by
  obtain ⟨A,B,hA,hB,h⟩ := h
  refine ⟨A,B,hA,hB,fun n hn => ⟨csSup_le ?_ ?_, (h n hn).2⟩⟩
  · exact (Set.nonempty_Ico.mpr zero_lt_one).image _
  · rintro _ ⟨y,hy,rfl⟩
    exact (h n hn).1 y hy

theorem UniformEstimate.uniform (h : UniformEstimate) :
    TendstoUniformlyOn (fun n y => entry n (column n y)) M atTop (Set.Ico (0:ℝ) 1) := by
  obtain ⟨A,B,_,_,h⟩ := h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun n => B * rate n) atTop (𝓝 0) := by
    simpa using tendsto_rate.const_mul B
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hn he y hy
  rw [dist_comm, Real.dist_eq]
  exact ((h n hn).1 y hy).trans_lt ((h n hn).2.trans_lt he)

/-- The boxed formula with exactly the index and normalization of Section 1. -/
theorem UniformEstimate.at_coupling (h : UniformEstimate) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ =>
      let k := ⌊(n:ℝ) / (Real.exp (4*K)-1)⌋₊
      2 * ((Bpoly n).coeff k : ℝ) /
        (((2*n).choose n : ℝ) * ((n+k-1).choose k : ℝ)))
      atTop (𝓝 (spontaneousMag (Real.exp (-4*K)))) := by
  have hy : Real.exp (-4*K) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have ht := h.uniform.tendsto_at hy
  simpa only [M, ite_eq_right (Real.exp_pos _).ne', column_coupling _ hK, entry_formula] using ht

theorem UniformEstimate.moving (h : UniformEstimate) {k : ℕ → ℕ} {y : ℝ}
    (hc : ContinuousWithinAt M (Set.Icc 0 1) y)
    (hy : Tendsto (fun n => node n (k n)) atTop (𝓝 y)) :
    Tendsto (fun n => entry n (k n)) atTop (𝓝 (M y)) := by
  obtain ⟨B,_,hb⟩ := h.grid
  have ht : Tendsto (fun n => B * rate n) atTop (𝓝 0) := by
    simpa using tendsto_rate.const_mul B
  have hm : Tendsto (fun n => M (node n (k n))) atTop (𝓝 (M y)) := by
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hy, ?_⟩)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Set.Ico_subset_Icc_self (node_mem hn _)
  have hdiff : Tendsto (fun n => entry n (k n) - M (node n (k n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs]
    exact hb n hn _
  simpa only [sub_add_cancel, zero_add] using hdiff.add hm

end Magnetization
