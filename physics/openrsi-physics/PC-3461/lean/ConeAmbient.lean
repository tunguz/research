import ConeGluing

/- Passing from a section to a spacetime neighbourhood and from the
regular cover to the two filled circles. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Cone
open Global Hopf AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {a b : Space} {x : E}
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {μ j c d : ℝ} {s : Set E} {f : E → E}
    {φ : Spacetime q ≃ₜ Spacetime w}

def horizontal : E →L[ℝ] E := v.smulRight T + AdSGeometry.r.smulRight M

theorem hderiv (p : Tangent) (x : E) :
    HasFDerivAt (fun z => leaf z p) horizontal x := by
  have h : (fun z => leaf z p) = fun z => horizontal z + inc p := by
    ext <;> simp [leaf,horizontal,T,M,inc]
  rw [h]
  exact horizontal.hasFDerivAt.add_const _

theorem along_base (iso : PatchIso a b s f) (hx : x ∈ s)
    (hf : ∀ z ∈ s, AdSGeometry.D f z T = c • T ∧ AdSGeometry.D f z M = c⁻¹ • M) :
    ∀ᶠ y in 𝓝 x, tail (f y) = tail (f (leaf x (tail y))) := by
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp iso.dom _ hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have sub (z : E) (hz : z ∈ Metric.ball x ε) : leaf z (tail y) ∈ s := by
    apply h
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hy hz ⊢
    exact ⟨hz.1,hz.2.1,hy.2.2⟩
  let g := fun z => tail (f (leaf z (tail y)))
  have dg (z : E) (hz : z ∈ Metric.ball x ε) : HasFDerivAt g (0 : E →L[ℝ] Tangent) z := by
    let p := leaf z (tail y)
    have et : tail.comp ((AdSGeometry.D f p).comp horizontal) = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      obtain ⟨e,l⟩ := hf p (sub z hz)
      simp [horizontal,e,l,show tail T = 0 from rfl,show tail M = 0 from rfl]
    rw [← et]
    exact tail.hasFDerivAt.comp z ((iso.df (sub z hz)).hasFDerivAt.comp z (hderiv _ _))
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball x ε).isPreconnected
    (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt) (fun z hz => (dg z hz).fderiv)
    hy (Metric.mem_ball_self hε)

theorem z_eq (a : Space) {x y : E} (h : tail x = tail y) : z a x = z a y := by
  have e : x = leaf x (tail y) := by rw [← h]; rfl
  exact (congrArg (z a) e).trans rfl

theorem ambientPatch (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (iso : PatchIso a b s f) (hx : x ∈ s)
    (rep : ∀ y ∈ s, projection b w (f y) = φ (projection a q y))
    (hf : ∀ y ∈ s, AdSGeometry.D f y T = c • T ∧ AdSGeometry.D f y M = c⁻¹ • M) :
    ∃ (U : Endo) (h : Unitary U 1),
      ∀ᶠ y in 𝓝 x, (φ (projection a q y)).2.2 = descend w U h (ang a y) := by
  obtain ⟨j,_,sc⟩ := iso.unitScale (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  have j1 : j=1 := by
    have ne : c ≠ 0 := by
      intro eq
      have hn := (hf _ hx).1
      rw [eq,zero_smul] at hn
      have u := (iso.bij _ hx).1 (hn.trans (map_zero _).symm)
      exact one_ne_zero (α := ℝ) (congrArg v u)
    rw [← sc.fixed _ hx,jac,(hf _ hx).1,(hf _ hx).2]
    simp [ne,show v T = 1 from rfl,show AdSGeometry.r T = 0 from rfl]
  subst j
  obtain ⟨U,h,eq⟩ := patch ha hb ma mb sc hx
  refine ⟨U,h,?_⟩
  filter_upwards [iso.dom.eventually_mem hx,along_base iso hx hf,
    tail.continuous.continuousAt.eventually eq] with y hy ey eqy
  rw [← rep y hy]
  apply congrArg (orbit w)
  apply Subtype.ext
  apply change_inj
  rw [action_change]
  exact (z_eq b ey).trans (eqy.trans rfl)

theorem extend {U : Endo} (h : Unitary U j) (ha : Twisted a)
    (reg : ∀ x ∈ band, (φ (projection a q x)).2.2 = descend w U h (ang a x))
    (p : Spacetime q) (z : S3) (e : orbit q z = p.2.2) :
    (φ p).2.2 = descend w U h z := by
  obtain ⟨V,R,y⟩ := p
  change orbit q z = y at e
  subst y
  obtain ⟨θ,hθ⟩ := point_surj z
  let F := fun t => (φ (V,R,orbit q (point t θ))).2.2
  let H := fun t => descend w U h (point t θ)
  have cf : ContinuousOn F I := (φ.continuous.comp_continuousOn
    (continuousOn_const.prodMk (continuousOn_const.prodMk
      ((orbit_cont q).comp_continuousOn (point_cont θ))))).snd.snd
  have ch : ContinuousOn H I := ((orbit_cont w).comp
    (action_cont U h)).comp_continuousOn (point_cont θ)
  have onJ : EqOn F H J := by
    intro t ht
    have eh := reg (pack a V R t θ) (by change X _ ∈ J; rwa [pack_X])
    rw [projection_pack ha,ang,pack_X,phase_pack ha] at eh
    exact eh
  have r := onJ.of_subset_closure cf ch Ioo_subset_Icc_self
    (by rw [show closure J = I from closure_Ioo (by norm_num)]) (coord_mem z)
  simpa only [F,H,hθ] using r

#print axioms along_base
#print axioms ambientPatch
#print axioms extend
end PC3461.Cone
end
