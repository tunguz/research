import OriginalSweep

/- Every coefficient of the original product metric pulls back to its computed proper-distance expression. -/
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

variable {p : H} {x : E} {w : Torus} {f : Domain → Action.T}

namespace Spatial
variable (b : Spatial A k w (args x) p f)
include b

theorem metric (u : E) :
    A.g p (f (args x)) (fderiv ℝ f (args x) (args u)) (fderiv ℝ f (args x) (args u)) =
      ξ u^2 + LensAxes.pair k.raw.H (ξ x) (Section.angle u) (Section.angle u) := by
  rw [vectors u]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul,b.g,Distance.metric,LensAxes.pair,dotProduct,Matrix.mulVec,Fin.sum_univ_two,
    Section.angle,Matrix.cons_val_zero,Matrix.cons_val_one,show (args x).2=ξ x from rfl]
  ring

theorem form (u : E) :
    A.h p (f (args x)) (fderiv ℝ f (args x) (args u)) =
      k.raw.radial (ξ x)*ξ u + dotProduct (k.raw.beta (ξ x)) (Section.angle u) := by
  rw [vectors u]
  simp [b.h,Distance.one,dotProduct,Fin.sum_univ_two,Section.angle,show (args x).2=ξ x from rfl]
  ring

theorem gaussian (law : ∀ t ∈ Ioo 0 k.L, ∀ r : Torus,
    F (r +ᵥ k.path t) = Distance.coefficient Λ k.raw t)
    (hx : ξ x ∈ Ioo 0 k.L) (u : E) :
    field A F p (sweep f x) (Jac (sweep f) x u) = Distance.gaussian Λ k.raw x u := by
  rw [b.deriv]
  change 2*v u*r u + A.g p (f (args x)) (fderiv ℝ f (args x) (args u))
    (fderiv ℝ f (args x) (args u)) + 2*r x*v u*A.h p (f (args x))
    (fderiv ℝ f (args x) (args u)) + r x^2*v u^2*F (A.coord p (f (args x))) = _
  rw [b.metric,b.form,b.point.self_of_nhds,Intrinsic.orbitPoint,
    law _ (show (args x).2 ∈ Ioo 0 k.L from hx)]
  rfl
end Spatial

#print axioms Spatial.metric
#print axioms Spatial.form
#print axioms Spatial.gaussian
end PC3461.Original
end
