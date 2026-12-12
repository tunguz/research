import MatchUnique

/- The jointly analytic singular-axis solution gives the actual ordinary
state wherever the volume coordinate is strictly positive. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def init (F : Input → Data) (z : Input) : S :=
  (F z, (F z).2.2.2 * ((tangent F z).1 / (F z).1),
    (F z).2.2.2 * ((tangent F z).2.1 / (F z).2.1))

variable {F : Input → Data} {x ε : ℝ} {a : Data}

theorem init_analytic (h : Equations F a x) : AnalyticAt ℝ (init F) (x,a) := by
  have d : AnalyticAt ℝ (tangent F) (x,a) :=
    ((ContinuousLinearMap.apply ℝ Data ((1,0):Input)).analyticAt _).comp h.joint.fderiv
  have q := analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp h.joint))
  exact h.joint.prod ((q.fun_mul ((analyticAt_fst.comp d).fun_div
    (analyticAt_fst.comp h.joint) h.pg.ne')).prod
    (q.fun_mul ((analyticAt_fst.comp (analyticAt_snd.comp d)).fun_div
      (analyticAt_fst.comp (analyticAt_snd.comp h.joint)) h.pp.ne')))

private theorem line (h : Equations F a x) :
    HasDerivAt (fun t => F (t,a)) (tangent F (x,a)) x :=
  h.joint.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,a))
    x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x a))

theorem init_flow (h : ∀ᶠ t in 𝓝 x, Equations F a t) (hx : 0<x) :
    Flow a.2.2.2 (fun t => init F (t,a)) x := by
  have e := h.self_of_nhds
  have q := e.pq hx
  have fg : HasDerivAt (warp F a) (warp F a x * (init F (x,a)).2.1 / area F a x) x := by
    apply (d₁ (line e)).congr_deriv
    have p := e.pg
    change _ = warp F a x * (area F a x * ((tangent F (x,a)).1 / warp F a x)) / area F a x
    field_simp
  have fp : HasDerivAt (lengthSq F a)
      (lengthSq F a x * (init F (x,a)).2.2 / area F a x) x := by
    apply (d₁ (d₂ (line e))).congr_deriv
    have p := e.pp
    change _ = lengthSq F a x *
      (area F a x * ((tangent F (x,a)).2.1 / lengthSq F a x)) / area F a x
    field_simp
  have u : (fun t => (init F (t,a)).2.1) =ᶠ[𝓝 x]
      fun t => area F a t * (deriv (warp F a) t/warp F a t) := by
    filter_upwards [h] with t ht
    rw [show deriv (warp F a) t=_ from (d₁ (line ht)).deriv]
    rfl
  have v : (fun t => (init F (t,a)).2.2) =ᶠ[𝓝 x]
      fun t => area F a t * (deriv (lengthSq F a) t/lengthSq F a t) := by
    filter_upwards [h] with t ht
    rw [show deriv (lengthSq F a) t=_ from (d₁ (d₂ (line ht))).deriv]
    rfl
  exact ⟨⟨e.pg,e.pp,q⟩,(fg.prodMk (fp.prodMk (e.dR.prodMk e.dQ))).prodMk
    ((e.u.congr_of_eventuallyEq u).prodMk (e.v.congr_of_eventuallyEq v))⟩

theorem start (p : positive a) :
    ∃ (F : Input → S) (ε : ℝ), 0 < ε ∧ ∀ b ∈ ball a ε,
      F (0,b) = axis b ∧ HasDerivAt (fun t => (F (t,b)).1.2.2.2) b.2.2.1 0 ∧
      (∀ t ∈ Ioo (-ε) ε, AnalyticAt ℝ F (t,b)) ∧
      ∀ t ∈ Ioo 0 ε, Launch b (fun x => F (x,b)) t := by
  obtain ⟨F,_,ε,he,_,_,_,e,_⟩ := AdSResolution.shooting a p.1 p.2.1 p.2.2
  refine ⟨init F,ε,he,?_⟩
  intro b hb
  obtain ⟨i,j⟩ := e b hb
  have z : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr he,he⟩
  have s := j _ z
  have y : init F (0,b) = axis b := by simp [init,i,axis]
  have d : HasDerivAt (area F b) b.2.2.1 0 := s.dQ.congr_deriv (by simp [AdSResponse.speed,i])
  have h : positive b := by
    simpa only [positive,warp,lengthSq,AdSResponse.speed,i] using And.intro s.pg (And.intro s.pp s.pr)
  refine ⟨y,d,fun t ht => init_analytic (j t ht),?_⟩
  intro t ht
  refine ⟨ht.1,h,y,(init_analytic s).comp (f:=fun x => (x,b))
    (analyticAt_id.prod analyticAt_const),d,?_⟩
  intro x hx
  have hy : x ∈ Ioo (-ε) ε := ⟨(neg_lt_zero.mpr he).trans hx.1,hx.2.trans_lt ht.2⟩
  exact init_flow ((isOpen_Ioo.eventually_mem hy).mono j) hx.1

#print axioms init_flow
#print axioms start
end PC3461.Match
end
