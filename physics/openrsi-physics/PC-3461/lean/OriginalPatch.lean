import OriginalExtension

/- Local metric representatives for possibly many-to-one chart projections. All continuous lifts through the specified point agree near that point. -/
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

structure Patch (X : Type*) [TopologicalSpace X] where
  dom : Set E
  proj : E → X
  sq : E → E → ℝ
  opened : IsOpen dom
  chart : IsLocalHomeomorphOn proj dom

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {𝒜 : Set (Patch X)} {ℬ : Set (Patch Y)} {𝒞 : Set (Patch Z)}
    {P : Patch X} {Q : Patch Y} {R : Patch Z} {x y : E} {f g : E → E}
    {φ : X ≃ₜ Y} {ψ : Y ≃ₜ Z} {c t : ℝ}

def Covers (𝒜 : Set (Patch X)) := ∀ x, ∃ P ∈ 𝒜, x ∈ P.proj '' P.dom

def Lift (P : Patch X) (Q : Patch Y) (φ : X ≃ₜ Y) (f : E → E) (x : E) :=
  ∀ᶠ z in 𝓝 x, Q.proj (f z) = φ (P.proj z)

def Carries (𝒜 : Set (Patch X)) (ℬ : Set (Patch Y)) (φ : X ≃ₜ Y) (c : ℝ) : Prop :=
  ∀ P ∈ 𝒜, ∀ Q ∈ ℬ, ∀ x ∈ P.dom, ∀ f : E → E, ContinuousAt f x → f x ∈ Q.dom →
    Lift P Q φ f x → ContDiffAt ℝ ∞ f x ∧ ∀ u, Q.sq (f x) (Jac f x u) = c*P.sq x u

theorem lift (hx : x ∈ P.dom) (hy : y ∈ Q.dom) (e : Q.proj y = φ (P.proj x)) :
    ∃ f : E → E, ContinuousAt f x ∧ f x=y ∧ Lift P Q φ f x := by
  obtain ⟨i,hi,ei⟩ := Q.chart _ hy
  let K := φ ∘ P.proj
  have h : K x = i y := by rw [← ei]; exact e.symm
  have ct : K x ∈ i.target := h.symm ▸ i.map_source hi
  have ck : ContinuousAt K x := φ.continuous.continuousAt.comp (P.chart.continuousAt hx)
  refine ⟨i.symm ∘ K,(i.symm.continuousAt ct).comp ck,?_,?_⟩
  · rw [Function.comp_apply,h,i.left_inv hi]
  filter_upwards [ck.eventually (i.open_target.eventually_mem ct)] with z hz
  rw [ei]
  exact i.right_inv hz

theorem same (h : Lift P Q φ f x) (j : Lift P Q φ g x)
    (hf : f x ∈ Q.dom) (eq : g x = f x) (cf : ContinuousAt f x) (cg : ContinuousAt g x) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨o,ho,e⟩ := Q.chart _ hf
  have u : g x ∈ o.source := eq.symm ▸ ho
  filter_upwards [cf.eventually (o.open_source.eventually_mem ho),
    cg.eventually (o.open_source.eventually_mem u),h,j] with y hy gy fy ey
  apply o.injOn hy gy
  rw [← e,fy,ey]

theorem Lift.trans (h : Lift P Q φ f x) (j : Lift Q R ψ g (f x))
    (cf : ContinuousAt f x) : Lift P R (φ.trans ψ) (g ∘ f) x := by
  filter_upwards [h,cf.eventually j] with y ey jy
  rw [Function.comp_apply,jy,ey]
  rfl

#print axioms lift
#print axioms same
#print axioms Lift.trans
end PC3461.Original
end
