import OrderFlux

/- Simultaneous vanishing of the second derivative and weighted third
derivative propagates by uniqueness of a regular linear system. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

private abbrev State := ℝ × ℝ × ℝ
private def field (u : Root) (z : State) : State :=
  (1,warp u z.1*z.2.2 / area u z.1 ^ 3,-10*area u z.1 ^ 2*z.2.1)

private def curve (u : Root) (x : ℝ) : State := (x,jet 2 u x,moment u x)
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

private theorem curve_d (hx : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (curve u) (field u (curve u x)) x := by
  refine ((hasDerivAt_id' _).prodMk ((jet_d u 2 hx).prodMk (dMoment u hx))).congr_deriv ?_
  have g := pg u (Ioo_subset_Icc_self hx)
  have p := pq u hx
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [field,curve,moment,mode]
  field_simp

private theorem empty_d (u : Root) (x : ℝ) : HasDerivAt empty (field u (empty x)) x := by
  simp only [field,empty,mul_zero,zero_div]
  exact (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))

theorem no_double (h : nonlinear u) (hx : x ∈ Ioo 0 (extent u))
    (z : jet 3 u x=0) : jet 2 u x ≠ 0 := by
  intro b
  have e : empty x=curve u x := by simp [empty,curve,moment,mode,z,b]
  obtain ⟨L,U,u₀,l⟩ := (continuous_field hx).exists_lipschitzOnWith
  have m : ∀ᶠ t in 𝓝 x, HasDerivAt (curve u) (field u (curve u t)) t :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ ht => curve_d ht
  have i : empty =ᶠ[𝓝 x] curve u := by
    refine ODE_solution_unique_of_eventually (v:=fun _ => field u) (s:=fun _ => U)
      (K:=L) (Eventually.of_forall (fun _ => l)) ?_ ?_ e
    · exact (Eventually.of_forall (empty_d u)).and ((empty_d u x).continuousAt u₀)
    exact m.and ((curve_d hx).continuousAt (show U ∈ 𝓝 (curve u x) by rwa [← e]))
  have j : jet 2 u =ᶠ[𝓝 x] fun _ => 0 :=
    i.mono fun _ k => congrArg (fun z => z.2.1) k.symm
  have r := (jet_analytic u 2).eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_Ioo hx j
  have k := r.of_subset_closure (jet_smooth u 2).continuousOn continuousOn_const Ioo_subset_Icc_self
    (show segment u ⊆ closure (Ioo 0 (extent u)) by rw [closure_Ioo (pos u).ne]; exact Subset.rfl)
  exact bend h (k (left_mem_Icc.mpr (pos u).le))

theorem simple (h : nonlinear u) (hx : x ∈ Ioo 0 (extent u))
    (z : jet 3 u x=0) : jet 4 u x ≠ 0 := by
  intro v
  have i : segment u ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have r := Ioo_subset_Icc_self hx
  have b := ((smooth_g u).differentiableOn (by simp) _ r).hasDerivWithinAt.hasDerivAt i
  have q := ((smooth_q u).differentiableOn (by simp) _ r).hasDerivWithinAt.hasDerivAt i
  have m := (jet_d u 3 hx).fun_div b (pg u r).ne'
  have e := (dMoment u hx).unique ((q.fun_pow 3).fun_mul m)
  rw [show 3+1=4 by rfl,v,z] at e
  simp only [mode,z,zero_mul,mul_zero,zero_div,sub_zero,add_zero] at e
  have p := pq u hx
  exact no_double h hx z ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 p.ne')))

#print axioms no_double
#print axioms simple
end PC3461.Nodal
end
