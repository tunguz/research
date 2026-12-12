import AdSFamily

/- The jointly analytic representative solves the equations on a product
neighborhood. The radius of equality supplied for any individual germ
need not be uniform in the initial data. -/
open Set Filter Topology Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSResponse
open AdSOrbit

variable {F : ℝ × Data → Data} {a y : Data} {ε : ℝ}
local notation "Jε" => Ioo (-ε) ε

def warp (F : ℝ × Data → Data) (y : Data) (x : ℝ) := (F (x,y)).1
def lengthSq (F : ℝ × Data → Data) (y : Data) (x : ℝ) := (F (x,y)).2.1
def speed (F : ℝ × Data → Data) (y : Data) (x : ℝ) := (F (x,y)).2.2.1
def area (F : ℝ × Data → Data) (y : Data) (x : ℝ) := (F (x,y)).2.2.2

structure Equations (F : ℝ × Data → Data) (y : Data) (x : ℝ) : Prop where
  joint : AnalyticAt ℝ F (x,y)
  pg : 0 < warp F y x
  pp : 0 < lengthSq F y x
  pr : 0 < speed F y x
  pq : 0 < x → 0 < area F y x
  dQ : HasDerivAt (area F y) (speed F y x) x
  dR : HasDerivAt (speed F y) (-2+6*warp F y x) x
  u : HasDerivAt (fun t => area F y t * (deriv (warp F y) t / warp F y t))
    (lengthSq F y x / warp F y x - 2 + 2*warp F y x) x
  v : HasDerivAt (fun t => area F y t * (deriv (lengthSq F y) t / lengthSq F y t))
    (y.2.2.2 / (warp F y x * lengthSq F y x ^ 2) - lengthSq F y x / warp F y x +
      2*warp F y x) x

private theorem extend {U V U' V' : ℝ → ℝ} (he : 0 < ε)
    (au : AnalyticOnNhd ℝ U Jε) (av : AnalyticOnNhd ℝ V Jε)
    (eu : U =ᶠ[𝓝 0] U') (ev : V =ᶠ[𝓝 0] V')
    (h : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt U' (V' x) x) :
    ∀ x ∈ Jε, HasDerivAt U (V x) x := by
  have ad : AnalyticOnNhd ℝ (deriv U) Jε := fun x hx => (au x hx).deriv
  have zero : (0:ℝ) ∈ Jε := ⟨neg_lt_zero.mpr he,he⟩
  have id : deriv U =ᶠ[𝓝 0] V := by
    filter_upwards [eu.eventually_nhds,ev,h] with x hx ex dx
    exact (EventuallyEq.deriv_eq hx).trans (dx.deriv.trans ex.symm)
  have eq := ad.eqOn_of_preconnected_of_eventuallyEq av isPreconnected_Ioo zero id
  exact fun x hx => (au x hx).differentiableAt.hasDerivAt.congr_deriv (eq hx)

private theorem slice (he : 0 < ε)
    (an : ∀ x ∈ Jε, AnalyticAt ℝ F (x,y))
    (pos : ∀ x ∈ Jε, 0 < warp F y x ∧ 0 < lengthSq F y x ∧ 0 < speed F y x)
    (rep : Represents F y)
    (hg : 0 < y.1) (hp : 0 < y.2.1) (hk : 0 < y.2.2.1) :
    F (0,y) = (y.1,y.2.1,y.2.2.1,0) ∧ ∀ x ∈ Jε, Equations F y x := by
  obtain ⟨G,P,Q,h⟩ := AdSEndpoint.existence hg hp hk y.2.2.2
  have e := rep G P Q h
  have init := e.self_of_nhds
  rw [h.g0,h.p0,h.slope,h.q0] at init
  have eg : warp F y =ᶠ[𝓝 0] G := e.mono (fun _ hx => congrArg Prod.fst hx)
  have ep : lengthSq F y =ᶠ[𝓝 0] P :=
    e.mono (fun _ hx => congrArg (fun z : Data => z.2.1) hx)
  have er : speed F y =ᶠ[𝓝 0] deriv Q :=
    e.mono (fun _ hx => congrArg (fun z : Data => z.2.2.1) hx)
  have eq : area F y =ᶠ[𝓝 0] Q :=
    e.mono (fun _ hx => congrArg (fun z : Data => z.2.2.2) hx)
  have af : AnalyticOnNhd ℝ (fun x => F (x,y)) Jε := fun x hx =>
    (an x hx).comp (f := fun t => (t,y)) (analyticAt_id.prod analyticAt_const)
  have ag : AnalyticOnNhd ℝ (warp F y) Jε := fun x hx =>
    analyticAt_fst.comp (af x hx)
  have ap : AnalyticOnNhd ℝ (lengthSq F y) Jε := fun x hx =>
    analyticAt_fst.comp (analyticAt_snd.comp (af x hx))
  have ar : AnalyticOnNhd ℝ (speed F y) Jε := fun x hx =>
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (af x hx)))
  have aq : AnalyticOnNhd ℝ (area F y) Jε := fun x hx =>
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (af x hx)))
  have dQ := extend he aq ar eq er
    (h.aq.eventually_analyticAt.mono (fun _ hz => hz.differentiableAt.hasDerivAt))
  have mono : StrictMonoOn (area F y) Jε := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) aq.continuousOn
    rw [interior_Ioo]
    intro x hx
    rw [(dQ x hx).deriv]
    exact (pos x hx).2.2
  refine ⟨init,?_⟩
  intro x hx
  obtain ⟨pg,pp,pr⟩ := pos x hx
  refine ⟨an x hx,pg,pp,pr,?_,dQ x hx,?_,?_,?_⟩
  · intro x0
    have zero : area F y 0 = 0 := eq.eq_of_nhds.trans h.q0
    exact zero.symm.trans_lt (mono ⟨neg_lt_zero.mpr he,he⟩ hx x0)
  · refine extend (V := fun t => -2+6*warp F y t) he ar ?_ er ?_ h.acc x hx
    · exact fun t ht => analyticAt_const.fun_add (analyticAt_const.fun_mul (ag t ht))
    · filter_upwards [eg] with t ht
      rw [ht]
  · refine extend (U := fun t => area F y t * (deriv (warp F y) t / warp F y t))
      (V := fun t => lengthSq F y t / warp F y t - 2 + 2*warp F y t)
      he ?_ ?_ ?_ ?_ h.u x hx
    · intro t ht
      exact (aq t ht).fun_mul ((ag t ht).deriv.fun_div (ag t ht) (pos t ht).1.ne')
    · intro t ht
      exact (((ap t ht).fun_div (ag t ht) (pos t ht).1.ne').fun_sub analyticAt_const).fun_add
        (analyticAt_const.fun_mul (ag t ht))
    · filter_upwards [eq,eg,eg.eventually_nhds] with t qt gt dt
      rw [qt,gt,EventuallyEq.deriv_eq dt]
    · filter_upwards [eg,ep] with t gt pt
      rw [gt,pt]
  · refine extend (U := fun t => area F y t * (deriv (lengthSq F y) t / lengthSq F y t))
      (V := fun t => y.2.2.2 / (warp F y t * lengthSq F y t ^ 2) -
        lengthSq F y t / warp F y t + 2*warp F y t)
      he ?_ ?_ ?_ ?_ h.v x hx
    · intro t ht
      exact (aq t ht).fun_mul ((ap t ht).deriv.fun_div (ap t ht) (pos t ht).2.1.ne')
    · intro t ht
      have g0 := (pos t ht).1.ne'
      have p0 := (pos t ht).2.1.ne'
      exact ((analyticAt_const.fun_div ((ag t ht).fun_mul ((ap t ht).pow 2))
        (mul_ne_zero g0 (pow_ne_zero 2 p0))).fun_sub
        ((ap t ht).fun_div (ag t ht) g0)).fun_add (analyticAt_const.fun_mul (ag t ht))
    · filter_upwards [eq,ep,ep.eventually_nhds] with t qt pt dt
      rw [qt,pt,EventuallyEq.deriv_eq dt]
    · filter_upwards [eg,ep] with t gt pt
      rw [gt,pt]

/-- A single open product works for all reduced equations, including the
initial slice. Only the identity near the origin on each individual
interval is assumed, with no uniform radius of representation. -/
theorem uniform_eqns (hg : 0 < a.1) (hp : 0 < a.2.1) (hk : 0 < a.2.2.1)
    (ha : AnalyticAt ℝ F (0,a)) (hr : ∀ᶠ y in 𝓝 a, Represents F y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ ball a ε,
      F (0,y) = (y.1,y.2.1,y.2.2.1,0) ∧ ∀ x ∈ Ioo (-ε) ε, Equations F y x := by
  obtain ⟨G,P,Q,h⟩ := AdSEndpoint.existence hg hp hk a.2.2.2
  have init := (hr.self_of_nhds G P Q h).self_of_nhds
  rw [h.g0,h.p0,h.slope,h.q0] at init
  have ng : 0 < (F (0,a)).1 := by rw [init]; exact hg
  have np : 0 < (F (0,a)).2.1 := by rw [init]; exact hp
  have nk : 0 < (F (0,a)).2.2.1 := by rw [init]; exact hk
  have pos : ∀ᶠ p in 𝓝 ((0:ℝ),a),
      0 < (F p).1 ∧ 0 < (F p).2.1 ∧ 0 < (F p).2.2.1 :=
    (ha.continuousAt.fst.tendsto.eventually (lt_mem_nhds ng)).and
      ((ha.continuousAt.snd.fst.tendsto.eventually (lt_mem_nhds np)).and
        (ha.continuousAt.snd.snd.fst.tendsto.eventually (lt_mem_nhds nk)))
  have sy : ContinuousAt (@Prod.snd ℝ Data) (0,a) := continuous_snd.continuousAt
  have data : ∀ᶠ p in 𝓝 ((0:ℝ),a),
      Represents F p.2 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2.1 :=
    (sy.tendsto.eventually hr).and ((sy.fst.tendsto.eventually (lt_mem_nhds hg)).and
      ((sy.snd.fst.tendsto.eventually (lt_mem_nhds hp)).and
        (sy.snd.snd.fst.tendsto.eventually (lt_mem_nhds hk))))
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and (pos.and data))
  refine ⟨ε,he,?_⟩
  intro y hy
  have near (x : ℝ) (hx : x ∈ Ioo (-ε) ε) : (x,y) ∈ ball ((0:ℝ),a) ε := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (by simpa only [Real.dist_eq, sub_zero] using abs_lt.mpr hx) hy
  obtain ⟨rep,gy,py,ky⟩ := (sub (near 0 ⟨neg_lt_zero.mpr he,he⟩)).2.2
  exact slice he (fun x hx => (sub (near x hx)).1)
    (fun x hx => (sub (near x hx)).2.1) rep gy py ky

theorem eventual_eqns (hg : 0 < a.1) (hp : 0 < a.2.1) (hk : 0 < a.2.2.1)
    (ha : AnalyticAt ℝ F (0,a)) (hr : ∀ᶠ y in 𝓝 a, Represents F y) :
    ∀ᶠ p in 𝓝 ((0:ℝ),a), Equations F p.2 p.1 := by
  obtain ⟨ε,he,all⟩ := uniform_eqns hg hp hk ha hr
  filter_upwards [ball_mem_nhds ((0:ℝ),a) he] with p h
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at h
  have hx : |p.1| < ε := by simpa only [Real.dist_eq, sub_zero] using h.1
  exact (all p.2 h.2).2 p.1 (abs_lt.mp hx)

#print axioms uniform_eqns
#print axioms eventual_eqns
end PC3461.AdSResponse
end
