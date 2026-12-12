import MatchResult

/- Joint analyticity of the actual shot at a regular interior point.
Start a little earlier so the last step has positive duration even for
nearby terminal positions. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {a : Data} {x : ℝ}

theorem propagation (h : Can a x) :
    AnalyticAt ℝ (fun p : Input => shot p.2 p.1) (x,a) ∧
      ∀ᶠ p in 𝓝 (x,a), Can p.2 p.1 := by
  obtain ⟨w,d⟩ := h
  let z := (a.2.2.2,w x)
  have hx : x ∈ Ioc 0 x := ⟨d.time,le_rfl⟩
  obtain ⟨F,ε,j⟩ := step (y:=z) (d.flow x hx).1
  have c : ContinuousAt (fun y => (a.2.2.2,w y)) x :=
    continuousAt_const.prodMk (d.flow x hx).2.continuousAt
  have n : ∀ᶠ y in 𝓝 x, (a.2.2.2,w y) ∈ ball z ε ∧ x-ε < y :=
    (c.eventually (ball_mem_nhds _ j.radius)).and (lt_mem_nhds (by linarith [j.radius]))
  obtain ⟨t,⟨m,e⟩,l⟩ := ((n.filter_mono (nhdsWithin_le_nhds (s:=Iio x))).and
    (Ioo_mem_nhdsLT d.time)).exists
  have b := d.shrink l.1 l.2.le
  rw [← b.shot] at m
  let H := fun p : Input => (p.2.2.2.2,shot p.2 t)
  have k : AnalyticAt ℝ H (x,a) := by
    have f : AnalyticAt ℝ (fun p : Input => shot p.2 t) (x,a) :=
      (analytic_shot (a:=a) (x:=t) ⟨_,b⟩).comp (f:=fun p : Input => p.2) (x:=(x,a)) analyticAt_snd
    exact (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).prod f
  have r : x-t ∈ Ioo (-ε) ε := ⟨by linarith [j.radius,l.2],by linarith⟩
  have f : AnalyticAt ℝ (fun p => F (p.1-t,H p)) (x,a) :=
    (j.analytic _ m _ r).comp (f:=fun p => (p.1-t,H p))
      ((analyticAt_fst.sub analyticAt_const).prod k)
  have cx : ContinuousAt (fun p : Input => p.1) (x,a) := continuous_fst.continuousAt
  have cy : ContinuousAt (fun p : Input => p.2) (x,a) := continuous_snd.continuousAt
  have i : ∀ᶠ p : Input in 𝓝 (x,a), Can p.2 p.1 ∧ shot p.2 p.1=F (p.1-t,H p) := by
    filter_upwards [cy.eventually b.reach.2,k.continuousAt.eventually (isOpen_ball.eventually_mem m),
      cx.eventually (lt_mem_nhds l.2),cx.eventually (gt_mem_nhds (show x<t+ε by linarith))]
      with p hp mp lp up
    exact j.travel hp mp lp.le (sub_lt_iff_lt_add'.mpr up)
  exact ⟨f.congr (i.mono fun _ l => l.2.symm),i.mono fun _ l => l.1⟩

#print axioms propagation
end PC3461.Nodal
end
