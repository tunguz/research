import RicciCovariance
import GaussianStatic

/- The Frobenius obstruction is natural under an isometric local
representative that intertwines the stationary fields. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.Ricci
open AdSGeometry

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2600000
open AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] Ricci.i₁ Ricci.i₁' Ricci.i₂ Ricci.i₂'

variable {a b : Chart} {f : E → E} {x : E}

theorem Pull.wedge (h : Pull a b f x) (sb : Smooth b (f x))
    (l : ∀ᶠ y in 𝓝 x, D f y T = T) (u w z : E) :
    Gaussian.wedge a x u w z = Gaussian.wedge b (f x) (D f x u) (D f x w) (D f x z) := by
  have ht (v : E) : D₂ f x v T=0 := by
    have d := (along h.d2 v).clm_apply (hasDerivAt_const (0:ℝ) T)
    have n : Tendsto (ray x v) (𝓝 0) (𝓝 x) := by simpa using (ray_d x v).continuousAt.tendsto
    have e : (fun t => D f (ray x v t) T) =ᶠ[𝓝 0] fun _ => T := n.eventually l
    simpa [D₂] using d.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)
  have d (v w : E) : dg a x v T w - dg a x w T v =
      dg b (f x) (D f x v) T (D f x w) - dg b (f x) (D f x w) T (D f x v) := by
    have sym : D₂ f x v w=D₂ f x w v := h.smooth.isSymmSndFDerivAt (by norm_num) v w
    rw [first h sb,first h sb,sym,ht,ht,l.self_of_nhds]
    simp
  simp only [Gaussian.wedge,h.met.self_of_nhds,d,l.self_of_nhds]

#print axioms Pull.wedge
end PC3461.Ricci
end
