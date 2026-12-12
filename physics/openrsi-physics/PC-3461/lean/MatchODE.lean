import MatchIntegral

/- Analytic dependence of the regular flow on an open product. The
analytic identity theorem upgrades germwise agreement to a common
interval of solution for all nearby initial states. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

abbrev Time := ℝ × Param

structure Step (F : Time → S) (y : Param) (ε : ℝ) : Prop where
  radius : 0 < ε
  initial : ∀ z ∈ ball y ε, F (0,z)=z.2
  analytic : ∀ z ∈ ball y ε, ∀ t ∈ Ioo (-ε) ε, AnalyticAt ℝ F (t,z)
  flow : ∀ z ∈ ball y ε, ∀ t ∈ Ioo (-ε) ε, Flow z.1 (fun s => F (s,z)) t

private theorem extend {K ε : ℝ} {w v : ℝ → S} (he : 0<ε)
    (an : AnalyticOnNhd ℝ w (Ioo (-ε) ε))
    (p : ∀ t ∈ Ioo (-ε) ε, regular (w t))
    (e : w =ᶠ[𝓝 0] v) (h : ∀ᶠ t in 𝓝 (0:ℝ), Flow K v t) :
    ∀ t ∈ Ioo (-ε) ε, Flow K w t := by
  have a : AnalyticOnNhd ℝ (deriv w) (Ioo (-ε) ε) := fun t ht => (an t ht).deriv
  have b : AnalyticOnNhd ℝ (vector K ∘ w) (Ioo (-ε) ε) :=
    fun t ht => (analytic_vector K (p t ht)).comp (an t ht)
  have z : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr he,he⟩
  have id : deriv w =ᶠ[𝓝 0] vector K ∘ w := by
    filter_upwards [e.eventually_nhds,h] with t et dt
    rw [EventuallyEq.deriv_eq et,dt.2.deriv,Function.comp_apply,et.self_of_nhds]
  have l := a.eqOn_of_preconnected_of_eventuallyEq b isPreconnected_Ioo z id
  exact fun t ht => ⟨p t ht,(an t ht).differentiableAt.hasDerivAt.congr_deriv (l ht)⟩

theorem step {y : Param} (h : regular y.2) : ∃ F ε, Step F y ε := by
  obtain ⟨F,a,b⟩ := Response.germ h
  obtain ⟨v,v₀,d⟩ := local_solution y.1 h
  have i : F (0,y) = y.2 := (b.self_of_nhds v v₀ d).self_of_nhds.trans v₀
  have p : regular (F (0,y)) := i.symm ▸ h
  have c : ContinuousAt (@Prod.snd ℝ Param) (0,y) := continuous_snd.continuousAt
  have e := a.eventually_analyticAt.and ((a.continuousAt.eventually (opened.eventually_mem p)).and
    (c.eventually (b.and (continuous_snd.continuousAt.eventually (opened.eventually_mem h)))))
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp e
  have near (z : Param) (hz : z ∈ ball y ε) (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      (t,z) ∈ ball ((0:ℝ),y) ε := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (by simpa only [Real.dist_eq,sub_zero] using abs_lt.mpr ht) hz
  have ok (z : Param) (hz : z ∈ ball y ε) :
      F (0,z)=z.2 ∧ ∀ t ∈ Ioo (-ε) ε, Flow z.1 (fun s => F (s,z)) t := by
    obtain ⟨g,r⟩ := (sub (near z hz 0 ⟨neg_lt_zero.mpr he,he⟩)).2.2
    obtain ⟨w,w₀,dw⟩ := local_solution z.1 r
    have l := g w w₀ dw
    refine ⟨l.self_of_nhds.trans w₀,extend he ?_ ?_ l dw⟩
    · exact fun t ht => (sub (near z hz t ht)).1.comp
        (f:=fun t => (t,z)) (analyticAt_id.prod analyticAt_const)
    exact fun t ht => (sub (near z hz t ht)).2.1
  exact ⟨F,ε,he,fun z hz => (ok z hz).1,fun z hz t ht => (sub (near z hz t ht)).1,
    fun z hz => (ok z hz).2⟩

theorem solution_analytic {K t : ℝ} {w : ℝ → S}
    (h : ∀ᶠ s in 𝓝 t, Flow K w s) : AnalyticAt ℝ w t := by
  obtain ⟨F,ε,b⟩ := step (y:=(K,w t)) h.self_of_nhds.1
  have c := mem_ball_self (x:=(K,w t)) b.radius
  have e : t-t ∈ Ioo (-ε) ε := by rw [sub_self]; exact ⟨neg_lt_zero.mpr b.radius,b.radius⟩
  let f := fun s => F (s-t,K,w t)
  have d : ∀ᶠ s in 𝓝 t, Flow K f s := by
    have n : ContinuousAt (fun s => s-t) t := by fun_prop
    filter_upwards [n.eventually (isOpen_Ioo.eventually_mem e)] with s hs
    have j := b.flow _ c _ hs
    exact ⟨j.1,by simpa only [mul_one,Function.comp_def,one_smul] using!
      (j.2.scomp s ((hasDerivAt_id' s).sub_const t))⟩
  have eq := flow_unique (w:=f) (v:=w) (by simp [f,b.initial _ c]) d h
  exact ((b.analytic _ c _ e).comp (f:=fun s => (s-t,K,w t)) (by fun_prop)).congr eq

#print axioms step
#print axioms solution_analytic
end PC3461.Match
end
