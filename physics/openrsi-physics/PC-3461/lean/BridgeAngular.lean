import BridgeSpacetime

/- Match the physical angular projection, on the full closed proper-distance interval, with the actual lens-space projection. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Bridge
open PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

def turnsRad (x : E) := (θ x/(2*Real.pi),η x/(2*Real.pi))
def direct (k : Track a d) (x : E) : ℝ × ℝ × H :=
  (v x,r x,LensLattice.reduce (turnsRad x) +ᵥ k.path (ξ x))

theorem turns_eq (M : Mat) (u : M.det=1) (x : E) : (2*Real.pi) •
    basis M u (turnsRad x) = M⁻¹ *ᵥ Section.angle x := by
  rw [← map_smul]
  have e : (2*Real.pi) • turnsRad x =
      (Section.angle x 0,Section.angle x 1) := by
    simp [turnsRad,Section.angle,mul_div_cancel₀ _ (show 2*Real.pi ≠ 0 by positivity)]
  rw [e,original_angle]

namespace Built
variable (o : Built k Λ)

def localAngle (x : E) := Distance.outputMap k.raw o.g.i.data o.g.M x
def normalize (x : E) := o.p.change (o.localAngle x)
def undo (x : E) := Distance.inputMap k.raw o.g.i.data o.g.M (o.p.undo x)

theorem localAngle_eq (x : E) : o.localAngle x =
    Global.shift (v x,r x/o.g.i.data.gamma (k.raw.volume (ξ x)),k.raw.volume (ξ x),0,0)
      (basis o.g.M o.g.orientation (turnsRad x)) := by
  have e : Section.angle (o.localAngle x) = (2*Real.pi) •
      basis o.g.M o.g.orientation (turnsRad x) := by
    rw [turns_eq]
    exact Section.back_angles _ _ _
  apply coords
  · rw [shift_v]; rfl
  · rw [shift_r]; rfl
  · rw [shift_x]; rfl
  · rw [shift_theta,show ∀ V R t, θ (V,R,t,0,0)=0 from fun _ _ _ => rfl,zero_add]
    exact congrFun e 0
  rw [shift_eta,show ∀ V R t, η (V,R,t,0,0)=0 from fun _ _ _ => rfl,zero_add]
  exact congrFun e 1

theorem normalized {x : E} (hx : ξ x ∈ Icc 0 k.L) :
    o.homeo (direct k x) = projection o.p.space o.u (o.normalize x) := by
  obtain ⟨y,h,l⟩ := clock o.g.i.geometry o.p hx
  have e := Orbit.transfer o.p o.glued o.axis₁ o.axis₂ (v x)
    (r x/o.g.i.data.gamma (k.raw.volume (ξ x))) y (turnsRad x)
  rw [o.path,h,l,index,o.p.right,← o.localAngle_eq] at e
  refine Eq.trans ?_ e
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change r x * o.radius (o.φ (LensLattice.reduce (turnsRad x) +ᵥ k.path (ξ x))) =
    o.p.c*(r x/o.g.i.data.gamma (k.raw.volume (ξ x)))
  rw [o.radius_eq hx]
  ring
end Built

#print axioms turns_eq
#print axioms Built.localAngle_eq
#print axioms Built.normalized
end PC3461.Bridge
end
