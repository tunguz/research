import OriginalMaps
import IntrinsicPotential

/- The equivalence of horizon pairs in the original spatial charts.
Neither a gauge choice nor preservation of the potential is stipulated. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace PC3461
open PC3461.Field PC3461.Action LensTorus Section

namespace Intrinsic
variable {x : Domain} {c d : Components}

theorem diff_congr {f g : Domain → ℝ} (e : f =ᶠ[𝓝 x] g) (i : Idx) :
    diff i f x = diff i g x := by
  have t : Tendsto (fun s : ℝ => x+s • basis i) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun s : ℝ => x+s • basis i) by fun_prop).tendsto 0
  exact (show (fun s : ℝ => f (x+s • basis i)) =ᶠ[𝓝 0]
    fun s => g (x+s • basis i) from t.eventually e).deriv_eq

theorem Components.coefficient_congr (g : c.g =ᶠ[𝓝 x] d.g) (b : c.h =ᶠ[𝓝 x] d.h) (Λ : ℝ) :
    c.coefficient Λ x=d.coefficient Λ x := by
  have t (i j l : Idx) :
      diff i (fun y => c.g y j l) x = diff i (fun y => d.g y j l) x :=
    diff_congr (g.mono fun y e => by rw [e]) i
  have u (i j : Idx) : diff i (fun y => c.h y j) x = diff i (fun y => d.h y j) x :=
    diff_congr (b.mono fun y e => by rw [e]) i
  simp only [coefficient,cov,Γ,t,u,g.self_of_nhds,b.self_of_nhds]
end Intrinsic

namespace Original
variable {H J : Type*} [TopologicalSpace H] [AddAction Torus H]
    [TopologicalSpace J] [AddAction Torus J]
    {A : MetricAtlas H} {A' : MetricAtlas J} {φ : H ≃ₜ J}

def HorizonIso (A : MetricAtlas H) (A' : MetricAtlas J) (φ : H ≃ₜ J) :=
  ∀ p q, ∀ x ∈ (A.coord p).source, ∀ f : T → T, ContinuousAt f x →
    f x ∈ (A'.coord q).source →
    (∀ᶠ y in 𝓝 x, A'.coord q (f y) = φ (A.coord p y)) →
    ContDiffAt ℝ ∞ f x ∧
      (∀ u v, A.g p x u v = A'.g q (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)) ∧
      ∀ u, A.h p x u = A'.h q (f x) (fderiv ℝ f x u)

def product (φ : H ≃ₜ J) : Body H ≃ₜ Body J :=
  (Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr φ)

theorem spatial_chart {p : H} {q : J} {x : T} (hx : x ∈ (A.coord p).source)
    (hy : φ (A.coord p x) ∈ (A'.coord q).target) :
    ∃ f : T → T, ContinuousAt f x ∧ f x ∈ (A'.coord q).source ∧
      ∀ᶠ y in 𝓝 x, A'.coord q (f y)=φ (A.coord p y) := by
  have c := φ.continuous.continuousAt.comp ((A.coord p).continuousAt hx)
  refine ⟨(A'.coord q).symm ∘ φ ∘ A.coord p,((A'.coord q).symm.continuousAt hy).comp (f:=φ ∘ A.coord p) c,
    (A'.coord q).map_target hy,?_⟩
  filter_upwards [c.eventually ((A'.coord q).open_target.eventually_mem hy)] with y e
    using (A'.coord q).right_inv e

theorem HorizonIso.rank (h : HorizonIso A A' φ) {p : H} {q : J} {x : T} {f : T → T}
    (hx : x ∈ (A.coord p).source) (c : ContinuousAt f x) (hy : f x ∈ (A'.coord q).source)
    (e : ∀ᶠ y in 𝓝 x, A'.coord q (f y)=φ (A.coord p y)) :
    Function.Bijective (fderiv ℝ f x) := by
  have inj : Function.Injective (fderiv ℝ f x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra n
    have z := A.positive p _ hx u n
    rw [(h p q _ hx f c hy e).2.1,hu,map_zero] at z
    simp at z
  exact ⟨inj,LinearMap.surjective_of_injective (f:=(fderiv ℝ f x).toLinearMap) inj⟩

#print axioms Intrinsic.Components.coefficient_congr
#print axioms HorizonIso.rank
end Original
end PC3461
end
