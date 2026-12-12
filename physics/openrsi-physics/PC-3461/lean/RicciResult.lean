import RicciFlux
import RicciIdentify
import RicciAtlas

/- The Einstein tensor equation Ric = −g for the full normalized
five-dimensional metric in every solid torus, including its central circle. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global

variable {a : Space} {x : E}

theorem regular (fa : Full a) (ha : Twisted a) (hx : x ∈ band) :
    Einstein a.chart x := by
  have jet := jets fa ha hx
  obtain ⟨u,v,w,U,V,W,eq⟩ := equations ha hx
  exact jet.einstein (fa x hx).smooth
    (nonsingular fun _ => nondegenerate (fa.reg hx) (fa.sym hx))
    (eq.trace jet.pg jet.pa jet.pp)

theorem atlas (fa : Full a) (ha : Twisted a) {s : ℝ} (hs : s^2 = 1)
    (d : Atlas.Filling a s) (hx : x ∈ Atlas.dom) :
    Atlas.Lorentz (d.field x) ∧ Polar (d.field x) ((asChart d.field).g x) ∧
    Smooth (asChart d.field) x ∧ Nonsingular (asChart d.field) x ∧
    Einstein (asChart d.field) x := by
  have h := d.signature fa ha hs hx
  exact ⟨h,polarized h,disk_smooth d fa ha hs hx,polar_invertible h,
    disk_extension d fa ha (fun _ hy => regular fa ha hy) hs hx⟩

#print axioms regular
#print axioms atlas
end PC3461.Ricci
end
