import OriginalLorentz

/- The five-dimensional Ricci contraction in every original chart, with the given Einstein constant. -/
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

theorem pull (hx : x ∈ domain A p) (D : Atlas.Filling α.space s)
    (hs : s^2=1) (hf : f x ∈ Atlas.dom) (cf : ContinuousAt f x)
    (h : Represents α.model A p s ψ f x) :
    Ricci.Pull (Ricci.asChart (field A F p))
      (Ricci.scaled (-Λ)⁻¹ (Ricci.asChart D.field)) f x := by
  have m := h.pull α.normal α.model.sphere α.equation α.potential D hs hx hf cf
  have sm := h.smooth α.normal α.model.sphere hx hf cf
  refine ⟨sm.of_le (by simp),rank hx F (f:=Jac f x) (b:=D.field (f x)) α.ne m,?_⟩
  have ev := (sm.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [(opened A p).eventually_mem hx,cf.eventually (Atlas.opened.eventually_mem hf),
    ev,h.eventually_nhds] with y hy fy cy ey
  intro i j
  have n := Represents.pull α.normal α.model.sphere α.equation α.potential D hs
    hy fy cy.continuousAt (show Represents α.model A p s ψ f y from ey)
  rw [Ricci.val,Ricci.polarized (α.signature hy),Ricci.polarized
    (D.signature α.complete.1 α.complete.2.1 hs fy),← map_add,n,n,n]
  rw [← mul_sub,← mul_sub,mul_div_assoc,inv_mul_cancel_left₀ α.ne]

include α
theorem einstein (hx : x ∈ domain A p) :
    Ricci.EinsteinAt Λ (Ricci.asChart (field A F p)) x := by
  obtain ⟨s,ψ,f,hs,hf,cf,h⟩ := α.disk_lift hx
  let D := Atlas.resolve α.complete.2.1 hs
  obtain ⟨_,_,sm,n,e⟩ := Ricci.atlas α.complete.1 α.complete.2.1 hs D hf
  apply (α.pull hx D hs hf cf h).covariance (α.smooth hx)
    (Ricci.polar_invertible (α.signature hx)) (Ricci.smooth_scale sm _)
    (n.scale (inv_ne_zero α.ne)) _ (Ricci.rescale n sm e α.model.p.neg)
  filter_upwards [Atlas.opened.eventually_mem hf] with y hy
  intro u w
  have l := Ricci.polarized (g:=D.field) (D.signature α.complete.1 α.complete.2.1 hs hy)
  rw [Ricci.val,Ricci.val,l,l,add_comm u w]
  ring
end Reduction

#print axioms Reduction.pull
#print axioms Reduction.einstein
end PC3461.Original
end
