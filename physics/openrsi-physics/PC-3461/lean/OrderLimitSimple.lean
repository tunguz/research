import OrderLimitEnds

/- Double zeros contradict interior uniqueness and the nonvanishing
first-axis normalization. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


namespace Oscillation
private abbrev State := ℝ × ℝ × ℝ
private def field (u : Root) (z : State) : State :=
  (1,z.2.2/area u z.1 ^ 4,(6-28*warp u z.1)*area u z.1 ^ 3*z.2.1)
private def curve (u : Root) (x : ℝ) : State :=
  (x,weighted u x,area u x ^ 4*deriv (weighted u) x)
private def empty (x : ℝ) : State := (x,0,0)

variable {u : Root} {x : ℝ}

private theorem continuous_field (hx : x ∈ Ioo 0 (extent u)) :
    ContDiffAt ℝ 1 (field u) (empty x) := by
  have h : segment u ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have cg := ((smooth_g u).contDiffAt h).of_le (m:=1) (by simp)
  have cq := ((smooth_q u).contDiffAt h).of_le (m:=1) (by simp)
  have p := pq u hx
  unfold field empty
  fun_prop (disch := dsimp; positivity)

private theorem curve_d (b : u ∈ regularClosure) (hx : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (curve u) (field u (curve u x)) x := by
  have w := ((extends_weighted u (Ioo_subset_Icc_self hx)).slice b hx).differentiableAt.hasDerivAt
  refine ((hasDerivAt_id' _).prodMk (w.prodMk (limit_sturm b hx))).congr_deriv ?_
  exact Prod.ext rfl (Prod.ext (mul_div_cancel_left₀ _ (pow_ne_zero 4 (pq u hx).ne')).symm rfl)

private theorem empty_d (u : Root) (x : ℝ) : HasDerivAt empty (field u (empty x)) x := by
  simp only [field,empty,mul_zero,zero_div]
  exact (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))

theorem simple (b : u ∈ regularClosure) (hx : x ∈ Ioo 0 (extent u))
    (z : weighted u x=0) : deriv (weighted u) x≠0 := by
  intro v
  have e : empty x=curve u x := by simp [empty,curve,z,v]
  obtain ⟨L,U,u₀,l⟩ := (continuous_field hx).exists_lipschitzOnWith
  have m : ∀ᶠ t in 𝓝 x, HasDerivAt (curve u) (field u (curve u t)) t :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ ht => curve_d b ht
  have i : empty =ᶠ[𝓝 x] curve u := by
    refine ODE_solution_unique_of_eventually (v:=fun _ => field u) (s:=fun _ => U)
      (K:=L) (Eventually.of_forall (fun _ => l)) ?_ ?_ e
    · exact (Eventually.of_forall (empty_d u)).and ((empty_d u x).continuousAt u₀)
    exact m.and ((curve_d b hx).continuousAt (show U ∈ 𝓝 (curve u x) by rwa [← e]))
  have j : weighted u =ᶠ[𝓝 x] fun _ => 0 :=
    i.mono fun _ k => congrArg (fun z => z.2.1) k.symm
  have a : AnalyticOnNhd ℝ (weighted u) (Ioo 0 (extent u)) :=
    fun _ ht => (extends_weighted u (Ioo_subset_Icc_self ht)).slice b ht
  have r := a.eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_Ioo hx j
  have k := r.of_subset_closure (smooth_weighted b).continuousOn continuousOn_const Ioo_subset_Icc_self
    (show segment u ⊆ closure (Ioo 0 (extent u)) by rw [closure_Ioo (pos u).ne]; exact Subset.rfl)
  exact (limit_ends b).1 (k (left_mem_Icc.mpr (pos u).le))

#print axioms simple
end Oscillation
end PC3461.Nodal
end
