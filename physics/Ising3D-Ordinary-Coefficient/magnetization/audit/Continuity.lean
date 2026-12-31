import Magnetization.Qualitative

/-! The Dini argument of Section 3 for the whole right-hand filter.
This check imports the qualitative argument alone, without Appendix A. -/

open Magnetization Filter Topology
namespace PaperAudit

theorem dini_response (hc : ContinuousOn M (Set.Icc 0 1)) :
    Tendsto response (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with h hh hh'
    have hp : 0 < h := hh
    exact ha.trans_le ((div_nonneg hp.le (by norm_num : (0:ℝ) ≤ 2)).trans
      ((tanh_bounds hp (le_of_lt hh')).1.trans (response_lower hp)))
  · obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((response_tendsto_of_continuous hc).eventually (gt_mem_nhds hb))).exists
    have hp := (field_mem hn).1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hp)] with h hh hh'
    refine lt_of_le_of_lt ?_ hs
    refine csSup_le ((Set.nonempty_Ioc.mpr zero_lt_one).image _) ?_
    rintro _ ⟨y,hy,rfl⟩
    exact (sub_le_sub (field_monotone hy hh hp (le_of_lt hh')) le_rfl).trans
      (le_response hy hp)

end PaperAudit

#print axioms PaperAudit.dini_response
