import PositiveGlobalChart

/-! Realize the tangent comparison as the actual Fréchet derivative
of a smooth change of coordinates on the covering cylinder. -/
open Set Matrix BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace PC3461.PositiveGlobal
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d} {Λ t : ℝ}

def angularMap (g : Gauge k Λ) : Vec →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => (angles g w 0,angles g w 1)
    map_add' := by
      intro v w
      simp [angles,rod,Matrix.mulVec_add,mul_add]
    map_smul' := by
      intro r w
      simp [angles,rod,Matrix.mulVec_smul]
      ring }

def cylinder (g : Gauge k Λ) (p : ℝ × Vec) : Point :=
  (index k p.1,angularMap g p.2)

variable (g : Gauge k Λ) {p : ℝ × Vec} (hp : p.1 ∈ Ioo 0 k.L)
include hp

theorem cylinder_smooth : ContDiffAt ℝ ∞ (cylinder g) p := by
  have h : ContDiffAt ℝ ∞ (index k) p.1 :=
    ((g.i.smooth_volume.contDiffAt (isOpen_Ioo.mem_nhds hp)).div_const _).sub contDiffAt_const
  exact (h.comp p contDiffAt_fst).prodMk
    ((angularMap g).contDiff.contDiffAt.comp p contDiffAt_snd)

theorem cylinder_tangent (v : ℝ × Vec) :
    fderiv ℝ (cylinder g) p v = tangent g p.1 v.1 v.2 := by
  have f := (speed_law g hp).1.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h := (angularMap g).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  exact (congrArg (fun L : (ℝ × Vec) →L[ℝ] Point => L v) (f.prodMk h).fderiv).trans (by
    apply Prod.ext
    · change v.1 * speed k p.1 = _
      exact mul_comm _ _
    rfl)

theorem cylinder_bijective : Function.Bijective (fderiv ℝ (cylinder g) p) := by
  rw [show ⇑(fderiv ℝ (cylinder g) p) = fun v => tangent g p.1 v.1 v.2 from
    funext (cylinder_tangent g hp)]
  exact tangent_bijective g hp

theorem cylinder_pull (hl : 0 < Λ) (r dv dr : ℝ) (v : ℝ × Vec) :
    normalized (profile g) (charge g) (cylinder g p).1 r dv dr (fderiv ℝ (cylinder g) p v) =
      proper k (Distance.coefficient Λ k.raw p.1) p.1 r dv dr v.1 v.2 := by
  rw [cylinder_tangent g hp]
  exact gaussian_pull g hp hl r dv dr v.1 v.2

#print axioms cylinder_smooth
#print axioms cylinder_tangent
#print axioms cylinder_bijective
#print axioms cylinder_pull
end PC3461.PositiveGlobal
end
