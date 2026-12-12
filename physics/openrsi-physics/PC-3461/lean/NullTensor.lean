import NullTest

/- Polarize the original product metric, transform it by the extended chart and evaluate in the null frame. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Null
open PC3461.Field Intrinsic Section
variable {c : Components} {x : Domain}

open AdSGeometry Global

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2600000
open AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] Ricci.i₁ Ricci.i₁' Ricci.i₂ Ricci.i₂'

variable {b : AdSGeometry.Chart} {y : E} {B : Domain → ℝ}
local notation "χ" => Original.args

open LensTorus
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ} {p : H} {f : Domain → Action.T}

def evaluated (A : MetricAtlas H) (F : H → ℝ) (p : H) (f : Domain → Action.T) (z u : E) :=
  Original.field A F p (Original.sweep f z) (D (Original.sweep f) z u)

theorem polar (sig : Atlas.Lorentz (Original.field A F p y)) (hy : y ∈ Original.domain A p)
    (u w : E) : (Ricci.asChart (Original.field A F p)).g y u w =
    v u*r w + v w*r u + A.g p (Original.rest y) (Original.rest u) (Original.rest w) +
    r y*(v u*A.h p (Original.rest y) (Original.rest w) +
      v w*A.h p (Original.rest y) (Original.rest u)) +
    r y^2*v u*v w*F (A.coord p (Original.rest y)) := by
  rw [Ricci.polarized sig]
  simp only [Original.field,map_add,_root_.add_apply]
  rw [A.sym p _ hy (Original.rest w) (Original.rest u)]
  ring

theorem compare (sign : Atlas.Lorentz (Original.field A F p (Original.sweep f y)))
    (bij : Function.Bijective (D (Original.sweep f) y)) (u w : E) :
    (Ricci.asChart (evaluated A F p f)).g y u w =
      (Ricci.asChart (Original.field A F p)).g (Original.sweep f y)
        (D (Original.sweep f) y u) (D (Original.sweep f) y w) := by
  have s : Atlas.Lorentz (evaluated A F p f y) :=
    sign.pull (D (Original.sweep f) y).toLinearMap bij
  rw [Ricci.polarized s,Ricci.polarized sign,evaluated,evaluated,evaluated,map_add]

theorem entries (a : Vacuum5 A Λ F) (i : Original.sweep f y ∈ Original.domain A p)
    (bij : Function.Bijective (D (Original.sweep f) y)) (d : DifferentiableAt ℝ f (χ y)) :
    Entries (Ricci.asChart (evaluated A F p f)) (Intrinsic.pull (A.g p) (A.h p) f)
      (F ∘ A.coord p ∘ f) y := by
  have s := a.signature p _ i
  have e (u w : E) : (Ricci.asChart (evaluated A F p f)).g y u w =
      v u*r w + v w*r u +
      A.g p (f (χ y)) (fderiv ℝ f (χ y) (χ u)) (fderiv ℝ f (χ y) (χ w)) +
      r y*(v u*A.h p (f (χ y)) (fderiv ℝ f (χ y) (χ w)) +
        v w*A.h p (f (χ y)) (fderiv ℝ f (χ y) (χ u))) +
      r y^2*v u*v w*F (A.coord p (f (χ y))) := by
    rw [compare s bij,polar s i,sweep_D d,sweep_D d]
    rfl
  exact ⟨polar_sym (s.pull (D (Original.sweep f) y).toLinearMap bij),
    fun u => by simp [e],by simp [e],fun j => by simp [e,Intrinsic.pull],
    fun j k => by simp [e,Intrinsic.pull]⟩

#print axioms polar
#print axioms compare
#print axioms entries
end PC3461.Null
end
