import OrderFamily

/- Derivatives measured inside the physical interval inherit the local
joint analytic extensions. This includes both one-sided endpoint jets. -/
open Set Metric Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {u : Root} {x : ℝ} {f : Root → ℝ → ℝ}

def jet (k : ℕ) (u : Root) := iteratedDerivWithin k (warp u) (segment u)

theorem Fits.next (h : Fits f x u) :
    Fits (fun z => derivWithin (f z) (segment z)) x u := by
  obtain ⟨H,a,e⟩ := h
  let F := fun p : Frame => fderiv ℝ H p (1,0)
  have m : AnalyticAt ℝ F (x,u.val) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):Frame)).analyticAt _).comp a.fderiv
  have c : ContinuousAt ambient (x,u) := ambient_cont.continuousAt
  refine ⟨F,m,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e,c.eventually a.eventually_analyticAt]
    with p j b l
  have d : HasDerivAt (fun t => H (t,p.2.val)) (F (ambient p)) p.1 :=
    b.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun t => (t,p.2.val)) p.1
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have r : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have y : f p.2 =ᶠ[𝓝[segment p.2] p.1] (fun t => H (t,p.2.val)) := by
    filter_upwards [(r.eventually j).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t jt lt
    exact jt lt
  exact (d.hasDerivWithinAt.congr_of_eventuallyEq_of_mem y l).derivWithin
    (uniqueDiffOn_Icc (pos p.2) _ l)

theorem Fits.slice (h : Fits f x u) (hx : x ∈ Ioo 0 (extent u)) :
    AnalyticAt ℝ (f u) x := by
  obtain ⟨H,a,e⟩ := h
  refine (a.comp (f:=fun t => (t,u.val)) (analyticAt_id.prod analyticAt_const)).congr ?_
  have r : Tendsto (fun t => (t,u)) (𝓝 x) (𝓝 (x,u)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [r.eventually e,isOpen_Ioo.mem_nhds hx] with t ht i
  exact (ht (Ioo_subset_Icc_self i)).symm

theorem jet_family (u : Root) (hx : x ∈ segment u) (k : ℕ) : Fits (jet k) x u := by
  induction k with
  | zero => unfold jet; simpa only [iteratedDerivWithin_zero] using family u hx
  | succ k ih =>
    have j := ih.next
    unfold jet
    simpa only [jet,iteratedDerivWithin_succ] using j

theorem jet_analytic (u : Root) (k : ℕ) :
    AnalyticOnNhd ℝ (jet k u) (Ioo 0 (extent u)) :=
  fun _ hx => (jet_family u (Ioo_subset_Icc_self hx) k).slice hx

theorem jet_eq (u : Root) (k : ℕ) (hx : x ∈ Ioo 0 (extent u)) :
    jet k u x=iteratedDeriv k (warp u) x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (pos u))
    ((family _ (Ioo_subset_Icc_self hx)).slice hx).contDiffAt (Ioo_subset_Icc_self hx)

theorem jet_d (u : Root) (k : ℕ) (hx : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (jet k u) (jet (k+1) u x) x := by
  have p := (jet_analytic u k _ hx).differentiableAt.hasDerivAt
  have m : segment u ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  apply p.congr_deriv
  simp only [jet,iteratedDerivWithin_succ,derivWithin_of_mem_nhds m]

theorem jet_smooth (u : Root) (k : ℕ) :
    ContDiffOn ℝ ∞ (jet k u) (segment u) := by
  induction k with
  | zero =>
    simp only [jet,iteratedDerivWithin_zero]
    exact (prof u).sys.cg
  | succ k ih =>
    simp only [jet,iteratedDerivWithin_succ]
    exact (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc (pos u))).mp ih |>.2

#print axioms jet_family
#print axioms jet_eq
#print axioms jet_d
#print axioms jet_smooth
end PC3461.Nodal
end
