import GlobalAtlas

/- Local representatives of the same quotient map differ by constant
periods. The regular spacetime metric and differential therefore give
chart-independent tests for a metric isometry. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

variable {a b : Space} {n m : ℕ} [NeZero n] [NeZero m] {x y : E}
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {f g : E → E}

/-- Transition functions are translations by fixed deck periods,
even for local lifts chosen without an a priori transition formula. -/
theorem transition (hb : Twisted b) (cf : ContinuousAt f x) (cg : ContinuousAt g x)
    (hf : f x ∈ band) (hg : g x ∈ band)
    (e : ∀ᶠ y in 𝓝 x, projection b w (f y) = projection b w (g y)) :
    ∃ t ∈ group b w, f =ᶠ[𝓝 x] fun z => shift (g z) t := by
  obtain ⟨t,ht,eq⟩ := (projects hb w (g x) (f x) hg hf).mp e.self_of_nhds.symm
  obtain ⟨chart,hit,proj⟩ := localChart hb w _ hf
  have c : ContinuousAt (fun z => shift (g z) t) x := cg.add continuousAt_const
  refine ⟨t,ht,?_⟩
  filter_upwards [e,cg.eventually (band_open.eventually_mem hg),
    cf.eventually (chart.open_source.eventually_mem hit),
    c.eventually (chart.open_source.eventually_mem (show shift (g x) t ∈ chart.source
      by rwa [← eq]))] with z ez hz h1 h2
  have e' := ez.trans (((projects hb w).period hz t).mpr ht)
  rw [proj] at e'
  exact chart.injOn h1 h2 e'

private theorem projBlock (h : Full a) (hx : x ∈ band) (u w : E) :
    a.chart.g x u w =
      a.chart.g x (u-hor x u) (w-hor x w) + a.chart.g x (hor x u) (hor x w) := by
  have van (z : E) {p : E} (hp : p ∈ V) : a.chart.g x (hor x z) p = 0 := by
    simp [hor,(h.reg hx).l _ hp,(h.reg hx).m _ hp]
  have left := van u (show w-hor x w ∈ V by simp [memV,hor])
  have right := (h.sym hx _ _).trans (van w (show u-hor x u ∈ V by simp [memV,hor]))
  simp only [map_sub,LinearMap.sub_apply] at left right ⊢
  linarith

theorem translation (h : Full a) (hx : x ∈ band) (t : Plane) (u w : E) :
    a.chart.g (shift x t) u w = a.chart.g x u w := by
  have hy : shift x t ∈ band := by change X (shift x t) ∈ J; rwa [shift_X]
  have horEq (u : E) : hor (shift x t) u = hor x u := by simp [hor,L]
  rw [projBlock h hy,projBlock h hx]
  congr 1
  · rw [horEq,horEq]
    have hu : u - hor x u ∈ V := by simp [memV,hor]
    have hw : w - hor x w ∈ V := by simp [memV,hor]
    rw [a.metric.vertical _ _ hu _ hw,a.metric.vertical _ _ hu _ hw,shift_X]
  · have A := h.reg hx
    have B := h.reg hy
    simp only [hor,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      A.ll,A.lm,A.ml,A.mm,B.ll,B.lm,B.ml,B.mm,a.metric.warp,shift_X,shift_r]

/-- A pointwise condition on regular chart representatives. Their
existence and invertibility of their differentials are consequences. -/
def Preserves (a b : Space) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (φ : Spacetime q → Spacetime w) : Prop :=
  ∀ x ∈ band, ∀ f : E → E, ContinuousAt f x → f x ∈ band →
    (∀ᶠ y in 𝓝 x, projection b w (f y) = φ (projection a q y)) →
    ContDiffAt ℝ 3 f x ∧
    ∀ z t, a.chart.g x z t = b.chart.g (f x) (D f x z) (D f x t)

variable {φ : Spacetime q ≃ₜ Spacetime w}

theorem Overlap.preserves (fb : Full b) (hb : Twisted b)
    (h : Overlap a b (projection a q) (projection b w) φ) : Preserves a b q w φ := by
  intro x hx f cf hf e
  obtain ⟨s,g,hs,iso,rep⟩ := h x hx ⟨_,hf,e.self_of_nhds⟩
  have eq : ∀ᶠ y in 𝓝 x, projection b w (f y) = projection b w (g y) := by
    filter_upwards [e,iso.dom.eventually_mem hs] with y he hy
    exact he.trans (rep _ hy).symm
  obtain ⟨t,_,et⟩ := transition hb cf (iso.df hs).continuousAt hf (iso.right _ hs) eq
  have sm : ContDiffAt ℝ 3 (fun y => shift (g y) t) x :=
    (iso.d3 _ hs).add contDiffAt_const
  have de : D f x = D g x := et.fderiv_eq.trans
    ((iso.df hs).hasFDerivAt.add_const (turn t)).fderiv
  exact ⟨sm.congr_of_eventuallyEq et,fun z p =>
    by rw [iso.met _ hs,de,et.self_of_nhds,translation fb (iso.right _ hs)]⟩

private theorem nondeg (fa : Full a) (hx : x ∈ band)
    (eq : ∀ z t, a.chart.g x z t = b.chart.g (f x) (D f x z) (D f x t)) :
    Function.Bijective (D f x) := by
  have hi : Function.Injective (D f x) := by
    intro z t e
    apply sub_eq_zero.mp
    apply AdSNormal.nondegenerate (fa.reg hx) (fa.sym hx)
    intro y
    rw [eq,map_sub,e,sub_self,map_zero,LinearMap.zero_apply]
  exact ⟨hi,LinearMap.surjective_of_injective (f := (D f x).toLinearMap) hi⟩

theorem Preserves.overlap (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (h : Preserves a b q w φ) : Overlap a b (projection a q) (projection b w) φ := by
  intro x hx hit
  obtain ⟨f,cf,e⟩ := lift ha hb hx φ φ.continuous.continuousAt hit
  have sm := (h x hx f cf e.self_of_nhds.1 (e.mono (fun _ hy => hy.2))).1
  have op := (band_open.eventually_mem hx).and
    ((sm.eventually (by norm_num)).and e.eventually_nhds)
  obtain ⟨ε,hε,inc⟩ := Metric.mem_nhds_iff.mp op
  have data (y) (hy : y ∈ Metric.ball x ε) := inc hy
  have src := fun y hy => (data y hy).1
  have tgt := fun y hy => (data y hy).2.2.self_of_nhds.1
  have met (y) (hy : y ∈ Metric.ball x ε) := (h y (src _ hy) f
    (data y hy).2.1.continuousAt (tgt y hy) ((data y hy).2.2.mono (fun _ ht => ht.2))).2
  refine ⟨Metric.ball x ε,f,Metric.mem_ball_self hε,?_,
    fun y hy => (data y hy).2.2.self_of_nhds.2⟩
  exact ⟨⟨Metric.isOpen_ball,fun _ hy => fa.reg (src _ hy),fun _ hy => fb.reg (tgt _ hy),
    fun _ hy => (data _ hy).2.1.of_le (by norm_num),
    fun _ hy => nondeg fa (src _ hy) (met _ hy),met⟩,
    (convex_ball x ε).isConnected ⟨x,Metric.mem_ball_self hε⟩,
    src,tgt,fun _ hy => (data _ hy).2.1,fun _ hy => fa _ (src _ hy),
    fun _ hy => fb _ (tgt _ hy)⟩

#print axioms transition
#print axioms translation
#print axioms Overlap.preserves
#print axioms Preserves.overlap
end PC3461.Global
end
