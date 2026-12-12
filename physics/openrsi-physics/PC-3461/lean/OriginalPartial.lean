import OriginalMaps

/- Compose arbitrary open local maps without preserving a preferred slice or either axis. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {𝒜 : Set (Patch X)} {ℬ : Set (Patch Y)} {𝒞 : Set (Patch Z)}
    {P : Patch X} {Q : Patch Y} {R : Patch Z} {x y : E} {f g : E → E}
    {φ : OpenPartialHomeomorph X Y} {ψ : OpenPartialHomeomorph Y Z} {c t : ℝ}

def LiftOn (P : Patch X) (Q : Patch Y) (φ : OpenPartialHomeomorph X Y) (f : E → E) (x : E) :=
  ∀ᶠ z in 𝓝 x, Q.proj (f z) = φ (P.proj z)

def CarriesOn (𝒜 : Set (Patch X)) (ℬ : Set (Patch Y)) (φ : OpenPartialHomeomorph X Y)
    (c : ℝ) : Prop :=
  ∀ P ∈ 𝒜, ∀ Q ∈ ℬ, ∀ x ∈ P.dom, P.proj x ∈ φ.source →
    ∀ f : E → E, ContinuousAt f x → f x ∈ Q.dom →
      LiftOn P Q φ f x → ContDiffAt ℝ ∞ f x ∧ ∀ u, Q.sq (f x) (Jac f x u) = c*P.sq x u

theorem Carries.partial_map {j : X ≃ₜ Y} (h : Carries 𝒜 ℬ j c) :
    CarriesOn 𝒜 ℬ j.toOpenPartialHomeomorph c := fun P p Q q x hx _ => h P p Q q x hx

theorem lift_on (hx : x ∈ P.dom) (hy : y ∈ Q.dom) (src : P.proj x ∈ φ.source)
    (e : Q.proj y = φ (P.proj x)) :
    ∃ f : E → E, ContinuousAt f x ∧ f x=y ∧ LiftOn P Q φ f x := by
  obtain ⟨i,hi,ei⟩ := Q.chart _ hy
  let K := φ ∘ P.proj
  have h : K x = i y := by rw [← ei]; exact e.symm
  have ct : K x ∈ i.target := h.symm ▸ i.map_source hi
  have ck : ContinuousAt K x := (φ.continuousAt src).comp (P.chart.continuousAt hx)
  refine ⟨i.symm ∘ K,(i.symm.continuousAt ct).comp ck,?_,?_⟩
  · rw [Function.comp_apply,h,i.left_inv hi]
  filter_upwards [ck.eventually (i.open_target.eventually_mem ct)] with z hz
  rw [ei]
  exact i.right_inv hz

theorem CarriesOn.trans (h : CarriesOn 𝒜 ℬ φ c) (j : CarriesOn ℬ 𝒞 ψ t) (b : Covers ℬ) :
    CarriesOn 𝒜 𝒞 (φ.trans ψ) (t*c) := by
  intro P hp R hr x hx src f cf hf e
  obtain ⟨Q,hq,z,hz,u⟩ := b (φ (P.proj x))
  obtain ⟨g,cg,eg,l⟩ := lift_on hx hz src.1 u
  have hg : g x ∈ Q.dom := eg.symm ▸ hz
  have sy : Q.proj (g x) ∈ ψ.source := by rw [l.self_of_nhds]; exact src.2
  have target : R.proj (f x) = ψ (Q.proj (g x)) := by
    rw [l.self_of_nhds]
    exact e.self_of_nhds
  obtain ⟨k,ck,ek,r⟩ := lift_on hg hf sy target
  have hk : k (g x) ∈ R.dom := ek.symm ▸ hf
  have eq : f =ᶠ[𝓝 x] k ∘ g := by
    obtain ⟨o,ho,v⟩ := R.chart _ hf
    have w : k (g x) ∈ o.source := ek.symm ▸ ho
    filter_upwards [cf.eventually (o.open_source.eventually_mem ho),
      (ck.comp cg).eventually (o.open_source.eventually_mem w),e,l,cg.eventually r]
        with y hy gy fy ey ry
    apply o.injOn hy gy
    rw [← v,fy,Function.comp_apply,ry,ey,OpenPartialHomeomorph.trans_apply]
  obtain ⟨sg,mg⟩ := h _ hp _ hq _ hx src.1 g cg hg l
  obtain ⟨sk,mk⟩ := j _ hq _ hr _ hg sy k ck hk r
  refine ⟨(sk.comp x sg).congr_of_eventuallyEq eq,fun w => ?_⟩
  unfold AdSGeometry.D
  rw [eq.self_of_nhds,eq.fderiv_eq,fderiv_comp x (sk.differentiableAt (by simp))
    (sg.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,Function.comp_apply,mk,mg,mul_assoc]

#print axioms Carries.partial_map
#print axioms lift_on
#print axioms CarriesOn.trans
end PC3461.Original
end
