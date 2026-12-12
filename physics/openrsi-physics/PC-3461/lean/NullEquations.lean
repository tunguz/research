import NullMixed

/- Restriction of the five-dimensional Einstein equation to a Gaussian null horizon, in arbitrary spatial coordinates. -/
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

namespace Frame
variable (h : Frame b c B y)
include h

theorem equation {Λ : ℝ} (e : Ricci.EinsteinAt Λ b y) : c.Equation Λ (χ y) := by
  apply Null.equation
  intro i j
  have l := h.contract e (Z i) (Z j)
  simp only [h.ti,h.mi,h.space,h.spatial.trace_ricci,h.here.zz] at l
  exact l

theorem coefficient {Λ : ℝ} (e : Ricci.EinsteinAt Λ b y) :
    B (χ y) = c.coefficient Λ (χ y) := by
  have l := h.contract e T M
  simp only [h.ttmm,h.mttm,h.itm,h.tm,mul_one] at l
  rw [potential]
  linarith

theorem induced {Λ : ℝ} (e : Ricci.EinsteinAt Λ b y) :
    c.Equation Λ (χ y) ∧ B (χ y) = c.coefficient Λ (χ y) :=
  ⟨h.equation e,h.coefficient e⟩

end Frame

#print axioms Frame.equation
#print axioms Frame.coefficient
#print axioms Frame.induced
end PC3461.Null
end
