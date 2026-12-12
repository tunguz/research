import SectionCoordinates

/- Identify the full reconstructed metric with the Gaussian null data before angular gauge fixing. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace PC3461.Section
open Polar PositiveReduction

variable {a b Λ x : ℝ} {d : OrbitData} {β : ℝ → Vec}
local notation "J" => Ioo a b
local notation "I" => Icc a b

open AdSGeometry Global

def sectionForm (d : OrbitData) (β : ℝ → Vec) (z u : W5) :=
  d.hRadial (ξ z) * ξ u + dotProduct (β (ξ z)) (angle u)

def sectionMetric (d : OrbitData) (z u : W5) :=
  ξ u^2/d.determinant (ξ z) + LensAxes.pair d (ξ z) (angle u) (angle u)

def gaussian (Λ : ℝ) (d : OrbitData) (β : ℝ → Vec) (z u : W5) :=
  2*v u*r u + sectionMetric d z u + 2*r z*v u*sectionForm d β z u +
    r z^2*v u^2*coefficient Λ d β (ξ z)

variable {A : Mat} {z : W5}

theorem angle_tangent (reg : RegularSphericalData a b d) (A : Mat) (hx : ξ z ∈ J)
    (u : W5) : angle (D (apply d A) z u) = A *ᵥ angle u := by
  rw [differential reg A hx]
  exact apply_angles d A u

theorem section_form (reg : RegularSphericalData a b d) (hx : ξ z ∈ J)
    (fo : (change A d).hAngular (ξ z) = Aᵀ *ᵥ β (ξ z)) (u : W5) :
    sectionForm d β (apply d A z) (D (apply d A) z u) = Norm.form (change A d) z u := by
  rw [sectionForm,angle_tangent reg A hx,differential reg A hx,Norm.form,fo]
  change d.hRadial (ξ z) * ξ u + dotProduct (β (ξ z)) (A *ᵥ angle u) =
    d.hRadial (ξ z) * ξ u + _ + _
  simp only [Matrix.mulVec_apply_eq_sum,dotProduct,Fin.sum_univ_two,angle,
    Matrix.transpose_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem section_metric (reg : RegularSphericalData a b d) (hm : A.det=1) (hx : ξ z ∈ J)
    (u : W5) : sectionMetric d (apply d A z) (D (apply d A) z u) =
      sectionMetric (change A d) z u := by
  rw [sectionMetric,angle_tangent reg A hx,differential reg A hx,sectionMetric,determinant hm]
  change ξ u^2/d.determinant (ξ z) + LensAxes.pair d (ξ z) (A *ᵥ angle u) (A *ᵥ angle u) = _
  unfold LensAxes.pair
  rw [Polar.gram,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec _ (Aᵀ),
    Matrix.vecMul_transpose]

theorem pullback (reg : RegularSphericalData a b d) (hm : A.det=1)
    (p : Norm.Frame Λ a b (change A d)) (hx : ξ z ∈ J)
    (he : generator d β (ξ z) = A.col 0)
    (fo : (change A d).hAngular (ξ z) = Aᵀ *ᵥ β (ξ z)) (u : W5) :
    gaussian Λ d β (apply d A z) (D (apply d A) z u) = Norm.metric (change A d) p.c z u u := by
  have h := (reg.gamma_positive _ (Ioo_subset_Icc_self hx)).ne'
  rw [gaussian,section_metric reg hm hx,section_form reg hx fo,
    show ξ (apply d A z) = ξ z from rfl,recover_coefficient reg hm p hx he,
    differential reg A hx,sectionMetric,Norm.form,Norm.metric]
  change 2*v u*(ξ u*deriv d.gamma (ξ z)*r z+d.gamma (ξ z)*r u) + _ +
    2*(d.gamma (ξ z)*r z)*v u*_ + (d.gamma (ξ z)*r z)^2*v u^2*_ = _
  rw [show d.gamma = (change A d).gamma from rfl] at h ⊢
  simp [OrbitData.hRadial,OrbitData.hAngular,LensAxes.pair,angle,Norm.raised,dotProduct,
    Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, OrbitData.gram]
  field_simp
  ring

#print axioms section_form
#print axioms section_metric
#print axioms pullback
end PC3461.Section
end
