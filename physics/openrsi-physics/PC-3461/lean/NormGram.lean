import NormCoordinates

/- The determinant and the angular Gram matrix transform as actual
quadratic forms on the entire closed interval. Thus the primitive
regularity conditions can be compared using one-sided derivatives. -/
open Set Filter Topology BiaxialHorizon Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Norm.Frame
open Global AdSGeometry PositiveReduction

variable {Λ a b x : ℝ} {d : OrbitData} (p : Frame Λ a b d)

theorem determinant (hx : x ∈ I) :
    p.space.data.determinant x = ((α a b)^2/(-Λ))*d.determinant (φ a b x) := by
  have pp := p.model.pp _ hx
  have c := p.pc
  have g := p.data.pg _ ((p.closed x).mpr hx)
  have nl := p.neg.ne
  change (horizonData p.G p.P (fun y => p.Qn y/p.G y) p.om).determinant x = _
  rw [horizonData_det _ _ _ _ pp.ne']
  unfold Qn Q G
  field_simp

theorem factor (a : Space) (x : ℝ) (w y : Plane) :
    LensAxes.pair a.data x w y =
    a.P x * (w 0 + a.ω x*w 1) * (y 0 + a.ω x*y 1) +
      (a.Q x / a.G x) / a.P x * w 1 * y 1 := by
  simp [LensAxes.pair,OrbitData.gram,Space.data,horizonData,
    Matrix.mulVec_apply_eq_sum,dotProduct,Fin.sum_univ_two]
  ring

include p in
theorem split (hx : x ∈ Icc a b) (w z : Plane) :
    d.g11 x*(w 0 + d.g12 x/d.g11 x*w 1)*(z 0 + d.g12 x/d.g11 x*z 1)
      +d.determinant x/d.g11 x*w 1*z 1 = LensAxes.pair d x w z := by
  have h := p.data.pp _ hx
  simp [LensAxes.pair,OrbitData.gram,OrbitData.determinant,
    Matrix.mulVec_apply_eq_sum,dotProduct,Fin.sum_univ_two]
  field_simp
  ring

theorem gram (hx : x ∈ I) (w z : Plane) :
    LensAxes.pair p.space.data x (p.angles w) (p.angles z) =
      -Λ*LensAxes.pair d (φ a b x) w z := by
  have hi := (p.closed x).mpr hx
  have c := p.pc
  have dl := p.delta_ne
  have l := p.neg.ne
  have pa := p.alpha_pos
  have hg := p.data.pg _ hi
  have hp := p.data.pp _ hi
  rw [factor,← p.split hi w z,angle₁,angle₁,angle₂,angle₂]
  change p.P x*(p.c*w 0+p.om x*(p.δ*w 1))*(p.c*z 0+p.om x*(p.δ*z 1))
    + (p.Qn x/p.G x)/p.P x*(p.δ*w 1)*(p.δ*z 1) = _
  have shear (w : Plane) : p.c*w 0+p.om x*(p.δ*w 1) =
      p.c*(w 0+d.g12 (φ a b x)/d.g11 (φ a b x)*w 1) := by
    unfold om
    field_simp
  rw [shear,shear,mul_add (-Λ)]
  congr 1
  · unfold P
    field_simp
  rw [mul_assoc _ (p.δ*w 1),mul_mul_mul_comm p.δ (w 1) p.δ,← sq,p.delta_sq]
  unfold Qn Q G P
  field_simp

#print axioms determinant
#print axioms gram
end PC3461.Norm.Frame
end
