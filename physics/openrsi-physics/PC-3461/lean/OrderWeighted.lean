import OrderExtension

/- The normalized mode W=(G''/defect)'/G and the coefficients of its
equation vary jointly on the closure, with the derivatives needed to
pass to the limit at a Kerr profile. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


open scoped ContDiff

def weighted (u : Root) (x : ℝ) :=
  derivWithin (curvature u) (segment u) x/warp u x

variable {u : Root} {x : ℝ}

theorem extends_weighted (u : Root) (i : x ∈ segment u) : Extends weighted x u := by
  obtain ⟨H,a,j⟩ := (extends_curvature u i).next
  obtain ⟨G,c,l⟩ := family u i
  have z : G (x,u.val)≠0 := (l.self_of_nhds i).symm.trans_ne (pg u i).ne'
  refine ⟨_,a.div c z,?_⟩
  filter_upwards [j,l] with t k d m b
  exact congrArg₂ (· / ·) (k m b) (d m)

theorem extends_area (u : Root) (i : x ∈ Ioo 0 (extent u)) : Extends area x u := by
  let j : Frame → Input := fun q => (q.1,input q.2)
  have b := original (a:=input u.val) (prof u).sys (prof u).first (prof u).second rfl
    (prof u).slope i
  have m : AnalyticAt ℝ j (x,u.val) := by unfold j input; fun_prop
  have y := (propagation b.1).1.comp (f:=j) m
  refine ⟨fun q => (shot (input q.2) q.1).1.2.2.2,analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp (analyticAt_fst.comp y))),?_⟩
  have t : ContinuousAt (@Prod.fst ℝ Root) (x,u) := continuous_fst.continuousAt
  have p : ContinuousAt (fun z : Sample => extent z.2 - z.1) (x,u) :=
    (continuous_extent.comp continuous_snd).continuousAt.sub continuous_fst.continuousAt
  filter_upwards [p.eventually (lt_mem_nhds (sub_pos.mpr i.2)),
    t.eventually (lt_mem_nhds i.1)] with z l r _ _
  have h := original (a:=input z.2.val) (prof z.2).sys (prof z.2).first (prof z.2).second
    rfl (prof z.2).slope (x:=z.1) ⟨r,sub_pos.mp l⟩
  simp only [ambient,h.2]
  rfl

theorem smooth_curvature (b : u ∈ regularClosure) : ContDiffOn ℝ ∞ (curvature u) (segment u) :=
  fun _ i => (extends_curvature _ i).smooth b i

theorem smooth_weighted (b : u ∈ regularClosure) : ContDiffOn ℝ ∞ (weighted u) (segment u) :=
  fun _ i => (extends_weighted _ i).smooth b i

theorem curvature_d (b : u ∈ regularClosure) (i : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (curvature u) (warp u x*weighted u x) x := by
  have r := Ioo_subset_Icc_self i
  refine (((smooth_curvature b).differentiableOn (by simp) _ r).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds i.1 i.2)).congr_deriv ?_
  rw [weighted,mul_div_cancel₀ _ (pg u r).ne']

theorem weighted_live (h : nonlinear u) (i : x ∈ segment u) :
    weighted u x=mode u x/defect u := by
  have e : EqOn (curvature u) (fun t => jet 2 u t/defect u) (segment u) :=
    fun _ m => curvature_live h m
  have d := (((jet_smooth u 2).differentiableOn (by simp) _ i).hasDerivWithinAt.div_const
    (defect u)).derivWithin (uniqueDiffOn_Icc (pos u) _ i)
  rw [weighted,derivWithin_congr e (e i)]
  rw [d,mode,show jet 3 u=derivWithin (jet 2 u) (segment u) by
    rw [jet,iteratedDerivWithin_succ]; rfl]
  ring

theorem approach_inside (i : x ∈ Ioo 0 (extent u)) :
    ∀ᶠ v in approach u, x ∈ Ioo 0 (extent v) ∧ nonlinear v := by
  have a := (continuous_extent.tendsto u).eventually (lt_mem_nhds i.2)
  filter_upwards [a.filter_mono (show approach u ≤ 𝓝 u from nhdsWithin_le_nhds),
    self_mem_nhdsWithin (s:=live) (a:=u)] with v r n
  exact ⟨⟨i.1,r⟩,n⟩

theorem Extends.interior {f : Root → ℝ → ℝ} (h : Extends f x u)
    (b : u ∈ regularClosure) (i : x ∈ Ioo 0 (extent u)) :
    Tendsto (fun v => f v x) (approach u) (𝓝 (f u x)) := by
  have a : Tendsto (fun v => (x,v)) (approach u) (𝓝 (x,u)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  exact h.limit b (Ioo_subset_Icc_self i) a ((approach_inside i).mono fun _ e =>
    ⟨Ioo_subset_Icc_self e.1,subset_closure (s:=live) e.2⟩)

#print axioms extends_weighted
#print axioms smooth_weighted
#print axioms weighted_live
#print axioms Extends.interior
end PC3461.Nodal
end
