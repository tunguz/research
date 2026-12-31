import Magnetization.RealModel
import Magnetization.Dini

/-! # Qualitative convergence without the susceptibility estimate -/
open IsingGalois Filter Topology
noncomputable section
namespace Magnetization

theorem field_monotone {y : ℝ} (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    MonotoneOn (magnetization y) (Set.Ioi 0) := by
  let K := Ising3D.p2F_K y
  rw [chP_aux_magnetization_eq y hy.1 hy.2]
  have hcv := (Ising3D.exAG_pressure_convex K).subset
    (Set.subset_univ (Set.Ioi (0:ℝ))) (convex_Ioi _)
  exact hcv.monotoneOn_deriv (fun h hh =>
    (Ising3D.exAG_mag_hasDerivAt K (Ising3D.p2F_K_nonneg _ hy) h hh).differentiableAt)

theorem continuous_fieldCurve (hc : ContinuousOn M (Set.Icc 0 1))
    (h : ℝ) (hh : 0 < h) : ContinuousOn (fieldCurve h) (Set.Icc 0 1) := by
  refine field_continuous ?_ hc hh ?_ ?_
  · intro n hn y hy
    have hb := Ising3D.exAG_moment_bound _ (Ising3D.p2F_K_nonneg y hy) n hn
    rw [chP_aux_moment_eq n hn y hy.1, abs_of_nonneg hb.1]
    exact hb.2.trans (min_le_left _ _)
  · intro y hy
    exact (magnetization_formula y hy.1 hy.2 h hh.ne').2.deriv
  intro y hy
  rw [M, ite_eq_right hy.1.ne']
  constructor
  · apply le_of_tendsto (zero_field_remainder y hy.1 hy.2).1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)]
      with x hx hx'
    exact field_monotone hy hx hh (le_of_lt hx')
  · rw [chP_aux_magnetization_eq y hy.1 hy.2]
    exact (Ising3D.exAG_mag_bounds _ (Ising3D.p2F_K_nonneg y hy) h hh).2

theorem response_tendsto_of_continuous (hc : ContinuousOn M (Set.Icc 0 1)) :
    Tendsto (fun n : ℕ => response (1 / Real.sqrt n)) atTop (𝓝 0) :=
  uniform_response_limit (uniform_field_limit hc (continuous_fieldCurve hc)
    (fun _ hy => field_monotone hy)
    (fun y hy => (zero_field_remainder y hy.1 hy.2).1)) response_at_scale_nonneg

theorem ResponseEstimate.qualitative (h : ResponseEstimate)
    (hc : ContinuousOn M (Set.Icc 0 1)) :
    TendstoUniformlyOn (fun n y => entry n (column n y)) M atTop (Set.Ico (0:ℝ) 1) := by
  obtain ⟨A,_,hb⟩ := h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => A * response (1 / Real.sqrt n)) atTop (𝓝 0) := by
    simpa using (response_tendsto_of_continuous hc).const_mul A
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hn he y hy
  rw [dist_comm, Real.dist_eq]
  exact (hb n hn y hy).trans_lt he

end Magnetization
