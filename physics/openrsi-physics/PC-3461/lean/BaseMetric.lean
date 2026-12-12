import GlobalCommon

/- The two-dimensional base metric pulled back by the chart projection.
The induced map on the base takes values in E with three zero coordinates
to let us work directly with the original overlap domain. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Base
open Global AdSGeometry

def g (x u w : E) := v u*r w + r u*v w - (r x)^2*v u*v w

@[simp] theorem vT : v T = 1 := rfl
@[simp] theorem rT : r T = 0 := rfl

theorem flip (x u w : E) : g x u w = g x w u := by unfold g; ring

theorem block {a : Space} {x : E} (h : Regular a.chart x) (u w : E) :
    a.chart.g x (hor x u) (hor x w) = a.chart.G x * g x u w := by
  simp only [hor,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,h.ll,h.lm,h.ml,h.mm,a.unit,g]
  ring

variable {a b : Space} {x : E} {s : Set E} {f : E → E} {j : ℝ}

theorem induced (h : Scaled a b s f 1 j) (hx : x ∈ s) (u w : E) :
    g x u w = g (f x) (D f x u) (D f x w) := by
  have dh (y : E) : D f x (hor x y) = hor (f x) (D f x y) := by
    have hy : y-hor x y ∈ V := by simp [memV,hor]
    obtain ⟨hv,hr⟩ := memV.mp (h.vert x hx _ hy)
    rw [map_sub,map_sub,sub_eq_zero] at hv hr
    rw [h.horizontal hx _ (by
      intro z hz
      simp [hor,(h.src x hx).l z hz,(h.src x hx).m z hz])]
    unfold hor
    rw [hv,hr]; rfl
  have e := h.met x hx (hor x u) (hor x w)
  rw [dh,dh,block (h.src x hx),block (h.tgt x hx),b.metric.warp,h.warpEq x hx,
    one_mul,← a.metric.warp] at e
  exact mul_left_cancel₀ (h.src x hx).pos.ne' e

structure Local (s : Set E) (f : E → E) : Prop where
  dom : IsOpen s
  conn : IsConnected s
  smooth : ∀ x ∈ s, ContDiffAt ℝ 2 f x
  met : ∀ x ∈ s, ∀ u w, g x u w = g (f x) (D f x u) (D f x w)
  onto : ∀ x ∈ s, ∀ y : E, ∃ p, v (D f x p) = v y ∧ r (D f x p) = r y

def trim : E →L[ℝ] E :=
  v.prod (r.prod 0)

@[simp] theorem trim_v (x : E) : v (trim x) = v x := rfl
@[simp] theorem trim_r (x : E) : r (trim x) = r x := rfl

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {φ : Spacetime q ≃ₜ Spacetime w}

def base (a : Space) (q : (ZMod m)ˣ) {w : (ZMod n)ˣ}
    (φ : Spacetime q ≃ₜ Spacetime w) (x : E) : E :=
  ((φ (projection a q x)).1,(φ (projection a q x)).2.1,0,0,0)

theorem represents (h : PatchIso a b s f) (rep : ∀ z ∈ s, projection b w (f z) = φ (projection a q z))
    (hx : x ∈ s) : base a q φ =ᶠ[𝓝 x] trim ∘ f := by
  filter_upwards [h.dom.eventually_mem hx] with y hy
  unfold base
  rw [← rep y hy]
  rfl

theorem actual (ha : Twisted a) (hb : Twisted b)
    (eq : Overlap a b (projection a q) (projection b w) φ)
    (hc : IsConnected (common a b q w φ)) : Local (common a b q w φ) (base a q φ) := by
  have step (x) (hx : x ∈ common a b q w φ) :
      ContDiffAt ℝ 2 (base a q φ) x ∧
      (∀ u z, g x u z = g (base a q φ x) (D (base a q φ) x u) (D (base a q φ) x z)) ∧
      (∀ y, ∃ p, v (D (base a q φ) x p) = v y ∧ r (D (base a q φ) x p) = r y) := by
    obtain ⟨s,f,hs,h,rep⟩ := eq _ hx.1 hx.2
    obtain ⟨j,_,sc⟩ := h.unitScale (Real.sqrt_pos.mpr ha.pos).ne' ha.law
    have e := represents h rep hs
    have df : D (base a q φ) x = trim.comp (D f x) :=
      e.fderiv_eq.trans (trim.hasFDerivAt.comp x (h.df hs).hasFDerivAt).fderiv
    refine ⟨(trim.contDiff.contDiffAt.comp x (h.smooth x hs)).congr_of_eventuallyEq e,?_,?_⟩
    · intro u z
      rw [e.eq_of_nhds,df]
      exact induced sc hs u z
    intro y
    obtain ⟨p,hp⟩ := (h.bij x hs).2 y
    rw [df]
    exact ⟨p,by rw [ContinuousLinearMap.comp_apply,trim_v,hp],by rw [ContinuousLinearMap.comp_apply,trim_r,hp]⟩
  exact ⟨common_open ha hb φ,hc,fun x hx => (step x hx).1,
    fun x hx => (step x hx).2.1,fun x hx => (step x hx).2.2⟩

#print axioms induced
#print axioms actual
end PC3461.Base
end
