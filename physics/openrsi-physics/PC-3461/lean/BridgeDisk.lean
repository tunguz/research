import BridgeLift

/- Metric equality in every differentiable representative of the action sweep in any completed disk chart, at regular source points. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Bridge
open PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}
namespace Built
variable (o : Built k Λ)

variable {x : E} {g : E → E} {s ψ : ℝ} {w : Torus}

theorem disk_pull (d₀ : Atlas.Filling o.p.space s) (hs : s^2=1)
    (hx : ξ x ∈ Ioo 0 k.L) (hg : g x ∈ Atlas.dom) (dg : DifferentiableAt ℝ g x)
    (e : ∀ᶠ y in 𝓝 x, Atlas.project o.u s ψ (g y) = o.homeo (position k w y))
    (u : E) :
    d₀.field (g x) (Jac g x u) = -Λ*Distance.gaussian Λ k.raw x u := by
  obtain ⟨f,m,h,j,p⟩ := o.representative w hx
  have tw := o.p.twisted
  have full := o.p.full
  have ne := (Atlas.interior tw o.u hs ψ hg).mp ⟨f x,m,j.self_of_nhds.trans e.self_of_nhds.symm⟩
  have slit := Disk.slit ne
  have dr := (Atlas.reg_smooth o.p.space s ψ slit).differentiableAt (by simp)
  have t := Atlas.transfer full tw (Global.identity full tw o.u) (h.differentiableAt (by simp))
    (dr.comp x dg) m (Atlas.reg_band o.p.space hs _ ψ hg ne) (by
      filter_upwards [e,j,dg.continuousAt.eventually (Atlas.opened.eventually_mem hg)] with y ey jy gy
      rw [Function.comp_apply,Atlas.rep tw hs _ _ _ gy,ey,jy]
      rfl) u
  rw [d₀.regular full hs ψ hg ne slit,← p]
  unfold AdSGeometry.D at *
  rw [fderiv_comp x dr dg] at t
  exact t.symm

end Built

#print axioms Built.disk_pull
end PC3461.Bridge
end
