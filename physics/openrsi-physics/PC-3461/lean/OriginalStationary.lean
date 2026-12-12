import OriginalHorizon
import RicciWedge

/- The differential intertwines stationary fields. Nonvanishing of the Frobenius three-form persists on the punctured solid torus. -/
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

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2600000
open AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] Ricci.i₁ Ricci.i₁' Ricci.i₂ Ricci.i₂'

variable {x : E} {s ψ χ : ℝ} {P : Space} {p : H} {f : E → E} {o : Built k Λ}

theorem direction (df : DifferentiableAt ℝ f x)
    (l : f ∘ ray x T =ᶠ[𝓝 0] ray (f x) T) :
    Jac f x T=T := (along df T).unique ((ray_d (f x) T).congr_of_eventuallyEq l)

theorem Represents.stationary (h : Represents o A p s ψ f x)
    (hf : f x ∈ Atlas.dom) (df : DifferentiableAt ℝ f x) :
    Jac f x T=T := by
  obtain ⟨q,hq,eq⟩ := Atlas.chart o.u s ψ _ hf
  have c : Tendsto (ray x T) (𝓝 0) (𝓝 x) := by simpa using (ray_d x T).continuousAt.tendsto
  apply direction df
  filter_upwards [c.eventually h,
    (df.continuousAt.tendsto.comp c).eventually (q.open_source.eventually_mem hq),
    ray_mem q.open_source hq T] with t ht it jt
  apply q.injOn it jt
  rw [←eq,Function.comp_apply,ht,show ray (f x) T t=Gaussian.time t (f x) from rfl,
    Gaussian.flow_chart,h.self_of_nhds,show ray x T t=Gaussian.time t x from rfl,Gaussian.time_eq]
  rfl

theorem stationary_reg (df : DifferentiableAt ℝ (Atlas.reg P s χ ψ) x) :
    Jac (Atlas.reg P s χ ψ) x T=T := by
  apply direction df
  filter_upwards with t
  change Atlas.reg P s χ ψ (Gaussian.time t x)=Gaussian.time t (Atlas.reg P s χ ψ x)
  rw [Gaussian.time_eq,Gaussian.time_eq]
  rfl

theorem disk_wedge (D : Atlas.Filling P s) (fa : Full P) (ha : Twisted P) (hs : s^2=1)
    (hx : x ∈ Atlas.dom) (hz : 0<Disk.t (Atlas.plane x)) (hr : r x ≠ 0)
    {t : ℝ} (ht : 0<t) : ∃ u w z, Gaussian.wedge (Ricci.scaled t (Ricci.asChart D.field))
      x u w z ≠ 0 := by
  let b := Atlas.reg P s (Disk.cart (Atlas.plane x)).arg 0
  have h : Ricci.Pull (Ricci.asChart D.field) P.chart b x :=
    Ricci.disk_pull D fa ha hs hx hz (Disk.slit hz)
  have k : b x ∈ band := Atlas.reg_band P hs _ _ hx hz
  have j : ∀ᶠ y in 𝓝 x, Jac b y T=T :=
    h.near.mono (fun _ m => stationary_reg (m.smooth.differentiableAt (by norm_num)))
  obtain ⟨u,l⟩ := h.bij.2 Ricci.Values.i
  obtain ⟨w,m⟩ := h.bij.2 e
  obtain ⟨z,n⟩ := h.bij.2 Ricci.Values.k
  refine ⟨u,w,z,?_⟩
  rw [Gaussian.scaling,h.wedge (fa _ k).smooth j,l,m,n,← Gaussian.scaling]
  exact Gaussian.nonstatic fa ha k hr ht

#print axioms Represents.stationary
#print axioms stationary_reg
#print axioms disk_wedge
end PC3461.Original
end
