import OriginalStationary

/- In every original chart the stationary field fails the Frobenius condition at some point. In fact the obstruction is nonzero over every free orbit off the horizon. -/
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

variable {p : H} {x : E} {s ψ : ℝ} {f : E → E}
namespace Reduction
variable [ContinuousVAdd Torus H] [T2Space H] (α : Reduction A Λ F)

theorem nonstatic_at (hx : x ∈ domain A p) (hr : r x≠0)
    (free : α.map (project A p x) ∈ projection α.space α.label '' band) :
    ∃ u w z, Gaussian.wedge (Ricci.asChart (field A F p)) x u w z ≠ 0 := by
  obtain ⟨s,ψ,f,hs,hf,cf,h⟩ := α.disk_lift hx
  have hit : Atlas.project α.label s ψ (f x) = α.map (project A p x) := h.self_of_nhds
  rw [← hit] at free
  have hz := (Atlas.interior α.complete.2.1 α.label hs ψ hf).mp free
  have rf : r (f x) ≠ 0 := by
    have e : r (f x) = r x * α.model.radius (α.model.φ (A.coord p (rest x))) :=
      congrArg (fun y : Spacetime α.label => y.2.1) hit
    rw [e]
    exact mul_ne_zero hr (α.model.radius_pos _).ne'
  let D := Atlas.resolve α.complete.2.1 hs
  obtain ⟨i,j,k,n⟩ := disk_wedge D α.complete.1 α.complete.2.1 hs hf hz rf
    (inv_pos.mpr (neg_pos.mpr α.model.p.neg))
  have b := α.pull hx D hs hf cf h
  have t : ∀ᶠ y in 𝓝 x, Jac f y T=T := by
    filter_upwards [b.near,cf.eventually (Atlas.opened.eventually_mem hf),h.eventually_nhds]
      with y by' hy ey
    exact Represents.stationary (o:=α.model) ey hy (by'.smooth.differentiableAt (by norm_num))
  obtain ⟨u,l⟩ := b.bij.2 i
  obtain ⟨w,m⟩ := b.bij.2 j
  obtain ⟨z,q⟩ := b.bij.2 k
  refine ⟨u,w,z,?_⟩
  rw [b.wedge (Ricci.smooth_scale (Ricci.disk_smooth D α.complete.1 α.complete.2.1 hs hf) _)
    t,l,m,q]
  exact n

include α in
theorem nonstatic (p : H) :
    ∃ x ∈ domain A p, r x≠0 ∧
      ∃ u w z, Gaussian.wedge (Ricci.asChart (field A F p)) x u w z ≠ 0 := by
  have i : M ∈ domain A p := A.at_zero p
  have r₀ : r M≠0 := one_ne_zero
  obtain ⟨x,h,j,l⟩ := ((frequent α.model i).and_eventually
    (((opened A p).eventually_mem i).and (r.continuous.continuousAt.eventually
      (isOpen_ne.eventually_mem r₀)))).exists
  exact ⟨x,j,l,α.nonstatic_at j l h⟩
end Reduction

#print axioms Reduction.nonstatic_at
#print axioms Reduction.nonstatic
end PC3461.Original
end
