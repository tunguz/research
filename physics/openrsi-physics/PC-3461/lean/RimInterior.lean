import RimLift

/- At a principal point a smooth inverse sweep recovers proper
distance and the two effective angles. Both amplitudes are positive. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace PC3461.Bridge.Built
open LensTorus Global PC3461.Action PC3461.Field Walk Orbit Rim
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] {a : Data H}
    {d : Line.Model H} {k : Track a d} {Λ : ℝ} (o : Built k Λ)

include o in
theorem section_smooth {t : ℝ} (ht : t ∈ Ioo 0 k.L) :
    ContDiffAt ℝ ∞ (fun y => (initial (index k y)).val) t := by
  have m : index k t ∈ J := by
    rw [← o.p.opened,index,o.p.right,← o.g.i.geometry.open_image]
    exact mem_image_of_mem _ ht
  have v : ContDiffAt ℝ ∞ (index k) t := by
    have u := o.g.i.smooth_volume.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
    unfold index Norm.Frame.ψ
    fun_prop
  have l : ContDiffAt ℝ ∞ (fun y => Real.sqrt ((1+index k y)/2)) t :=
    (((contDiffAt_const.add v).div_const 2).sqrt (by linarith [m.1]))
  have r : ContDiffAt ℝ ∞ (fun y => Real.sqrt ((1-index k y)/2)) t :=
    (((contDiffAt_const.sub v).div_const 2).sqrt (by linarith [m.2]))
  apply ((Complex.ofRealCLM.contDiff.contDiffAt.comp t l).prodMk
      (Complex.ofRealCLM.contDiff.contDiffAt.comp t r)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    using initial_val (o.at_time (Ioo_subset_Icc_self hx)).1

variable [T2Space H] [ContinuousVAdd Torus H]

theorem regular_lift {t : ℝ} (ht : t ∈ Ioo 0 k.L) : o.Lift (k.path t) 0 := by
  obtain ⟨p,n,z,b,w,hb,s,eq,_⟩ := k.inner ht
  let x : Domain := (0,z)
  have e : Rel a p (k.path t) (x.2 • n) 0 (w+LensLattice.reduce x.1) := by
    refine ⟨s.self_of_nhds.inside,(a.action.chart _).at_zero,?_⟩
    simpa [x,Data.coord,(a.action.chart (k.path t)).center] using eq.self_of_nhds.symm
  obtain ⟨f,e₀,c,r,_⟩ := inverse_mapping (smooth_sweep e) (Field.onto s.self_of_nhds e)
  have im : sweep a p (k.path t) n w x = 0 := e.at_point
  rw [im] at e₀ c r
  have h : Tendsto f (𝓝 0) (𝓝 x) := by simpa only [e₀] using c.continuousAt.tendsto
  let u (y : T) := t+((f y).2-z)*b
  have u₀ : u 0=t := by simp [u,e₀,x]
  have cu : ContDiffAt ℝ ∞ u 0 := by unfold u; fun_prop
  have tu : Tendsto u (𝓝 0) (𝓝 t) := by simpa only [u₀] using cu.continuousAt.tendsto
  have sec := o.section_smooth (show u 0 ∈ Ioo 0 k.L by rw [u₀]; exact ht)
  refine o.by_action (v:=fun y => (f y).1) (f:=fun y => initial (index k (u y)))
    (sec.comp 0 cu) c.fst ?_
  filter_upwards [h.eventually (rel_near e),r,tu.eventually eq,
      tu.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy hy' iy jy
  refine ⟨_,(o.at_time (Ioo_subset_Icc_self jy)).2,?_⟩
  have line : z+(u y-t)*b=(f y).2 := by unfold u; linear_combination ((f y).2-z)*hb
  have a' := hy.eq
  rw [hy'] at a'
  rw [iy,line,←add_vadd,add_comm,a',zero_vadd]

#print axioms section_smooth
#print axioms regular_lift
end PC3461.Bridge.Built
end
