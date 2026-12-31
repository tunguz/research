import Magnetization.Limits

/-! Eventual positivity on compact sets in the ordered phase (Section 1). -/

open Filter Topology IsingGalois

namespace Magnetization

/-- The same threshold works for every column of every sufficiently late
row whose grid node lies in the specified compact set. -/
theorem UniformEstimate.eventually_positive (h : UniformEstimate)
    {S : Set ℝ} (hc : IsCompact S) (hM : ContinuousOn M S)
    (hp : ∀ y ∈ S, 0 < M y) :
    ∀ᶠ n in atTop, ∀ k : ℕ, node n k ∈ S → 0 < (Bpoly n).coeff k := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hS hM
  obtain ⟨B, _, hb⟩ := h.grid
  have ht : Tendsto (fun n ↦ B * rate n) atTop (𝓝 0) := by
    simpa using tendsto_rate.const_mul B
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds (hp y hy))] with n hn he k hk
  have hl : 0 < entry n k := by
    have herr := (abs_le.mp (hb n hn k)).1
    have hyk : M y ≤ M (node n k) := hmin hk
    change B * rate n < M y at he
    linarith
  have hnum := (div_pos_iff_of_pos_right (mul_pos (central_pos n) (multiplicity_pos hn k))).mp hl
  change (0:ℝ) < ((Bpoly n).coeff k : ℝ) at hnum
  exact_mod_cast hnum

end Magnetization
