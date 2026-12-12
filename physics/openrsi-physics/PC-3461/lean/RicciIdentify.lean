import RicciDerivatives
import RicciJets

/- Both metric jets of the actual spacetime as the frozen-frame data. -/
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

open Global ProfileData
variable {a : Space} {x : E}

theorem dg_field (fa : Full a) (ha : Twisted a) (hx : x ∈ band) (p u w : E) :
    dg a.chart x p u w = (fields a).g1 x p u w := by
  have he : (fun t => a.chart.g (ray x p t) u w) =ᶠ[𝓝 (0:ℝ)]
      (fun t => (fields a).g0 (ray x p t) u w) :=
    (ray_mem band_open hx p).mono fun _ ht => eval fa ht u w
  exact he.deriv_eq.trans (derivative (good ha hx) p u w).deriv

theorem jets (fa : Full a) (ha : Twisted a) (hx : x ∈ band) :
    Jets a.chart x ((fields a).values x) (a.ω (ξ x)) := by
  have g := a.model.pg _ (Ioo_subset_Icc_self hx)
  have p := a.model.pp _ (Ioo_subset_Icc_self hx)
  have q := a.model.pq _ hx
  refine ⟨g,div_pos g q,p,div_pos (div_pos q g) p,fun u w =>
    (eval fa hx u w).trans ((fields a).eval0 x u w),fun l u w =>
    (dg_field fa ha hx l u w).trans ((fields a).eval1 x l u w),?_⟩
  intro l d u w
  have he : (fun t => dg a.chart (ray x l t) d u w) =ᶠ[𝓝 (0:ℝ)]
      (fun t => (fields a).g1 (ray x l t) d u w) :=
    (ray_mem band_open hx l).mono fun _ ht => dg_field fa ha ht d u w
  exact he.deriv_eq.trans (derivative₂ (good ha hx) l d u w).deriv

#print axioms dg_field
#print axioms jets
end PC3461.Ricci
end
