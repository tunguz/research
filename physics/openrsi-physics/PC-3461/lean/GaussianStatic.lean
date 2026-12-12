import GaussianHorizon

/- Frobenius three-form of the horizon generator. A single component
is nonzero throughout the regular chart away from the horizon. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Gaussian
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
open Global Atlas Ricci
variable {a : Space} {s : ℝ} {x : E} (d : Filling a s)

open Ricci.Values Ricci.ProfileData

def wedge (b : Chart) (x u w z : E) :=
  b.g x T u*(dg b x w T z-dg b x z T w) +
  b.g x T w*(dg b x z T u-dg b x u T z) +
  b.g x T z*(dg b x u T w-dg b x w T u)

theorem scaling (b : Chart) (x u w z : E) (t : ℝ) :
    wedge (scaled t b) x u w z = t^2*wedge b x u w z := by
  simp only [wedge,val,scale_d]
  ring

theorem frobenius (fa : Full a) (ha : Twisted a) (hx : x ∈ band) :
    wedge a.chart x i e k = -(r x)^2*Real.sqrt a.K/a.G (ξ x) := by
  have raw : wedge a.chart x i e k = -(r x)^2*a.P (ξ x)^2*deriv a.ω (ξ x) := by
    simp only [wedge,eval fa hx,dg_field fa ha hx,g0,ProfileData.g1,fields,baseTerm,ProfileData.α,i,e,k,T]
    simp [v,r,ξ,θ,η]
    ring
  have gp := a.model.pg (ξ x) (Ioo_subset_Icc_self hx)
  have pp := a.model.pp (ξ x) (Ioo_subset_Icc_self hx)
  rw [raw,(ha.law (ξ x) hx).deriv]
  field_simp

theorem nonstatic (fa : Full a) (ha : Twisted a) (hx : x ∈ band) (hr : r x ≠ 0)
    {t : ℝ} (ht : 0 < t) : wedge (scaled t a.chart) x i e k ≠ 0 := by
  rw [scaling,frobenius fa ha hx]
  exact mul_ne_zero (pow_ne_zero _ ht.ne') (div_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero _ hr)) (Real.sqrt_pos.mpr ha.pos).ne')
    (a.model.pg _ (Ioo_subset_Icc_self hx)).ne')

#print axioms frobenius
#print axioms nonstatic
end PC3461.Gaussian
end
