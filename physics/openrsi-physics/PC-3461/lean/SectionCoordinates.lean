import SectionCoefficient

/- Explicit change back to the original angles and the unwarped Gaussian null radius. -/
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
abbrev W5 := AdSGeometry.E
def angle (x : W5) : Vec := ![θ x,η x]
def row (A : Mat) (i : Fin 2) : W5 →L[ℝ] ℝ := (A i 0 • θ) + (A i 1 • η)

theorem row_val (A : Mat) (i) (x) : row A i x = (A *ᵥ angle x) i := by
  simp only [row,angle,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two]
  rfl

def apply (d : OrbitData) (A : Mat) (x : W5) : W5 :=
  (v x,d.gamma (ξ x)*r x,ξ x,row A 0 x,row A 1 x)

def back (d : OrbitData) (A : Mat) (x : W5) : W5 :=
  (v x,r x / d.gamma (ξ x),ξ x,row A⁻¹ 0 x,row A⁻¹ 1 x)

theorem apply_angles (d : OrbitData) (A : Mat) (x : W5) :
    angle (apply d A x) = A *ᵥ angle x := by
  ext i
  fin_cases i
  · exact row_val A 0 x
  · exact row_val A 1 x

theorem back_angles (d : OrbitData) (A : Mat) (x : W5) :
    angle (back d A x) = A⁻¹ *ᵥ angle x :=
  apply_angles d A⁻¹ x

variable {A : Mat} {z : W5}

theorem reversible (reg : RegularSphericalData a b d) (hm : A.det=1) (hx : ξ z ∈ J) :
    back d A (apply d A z) = z ∧ apply d A (back d A z) = z ∧
    ContDiffAt ℝ ∞ (apply d A) z ∧ ContDiffAt ℝ ∞ (back d A) z := by
  have hi : IsUnit A.det := hm.symm ▸ isUnit_one
  have hd := (reg.gamma_positive _ (Ioo_subset_Icc_self hx)).ne'
  have gd : ContDiffAt ℝ ∞ (fun t => d.gamma (ξ t)) z :=
    (reg.smooth_gamma.contDiffAt (Icc_mem_nhds hx.1 hx.2)).comp z ξ.contDiff.contDiffAt
  have el : angle (back d A (apply d A z)) = angle z := by
    rw [back_angles,apply_angles,mulVec_mulVec,Matrix.nonsing_inv_mul A hi,one_mulVec]
  have er : angle (apply d A (back d A z)) = angle z := by
    rw [apply_angles,back_angles,mulVec_mulVec,Matrix.mul_nonsing_inv A hi,one_mulVec]
  refine ⟨?_,?_,v.contDiff.contDiffAt.prodMk ((gd.mul r.contDiff.contDiffAt).prodMk
      (ξ.contDiff.contDiffAt.prodMk ((row A 0).contDiff.contDiffAt.prodMk
        (row A 1).contDiff.contDiffAt))),
    v.contDiff.contDiffAt.prodMk ((r.contDiff.contDiffAt.div gd hd).prodMk
      (ξ.contDiff.contDiffAt.prodMk ((row A⁻¹ 0).contDiff.contDiffAt.prodMk
        (row A⁻¹ 1).contDiff.contDiffAt)))⟩
  · apply coords
    · rfl
    · change d.gamma (ξ z)*r z/d.gamma (ξ z) = _
      field_simp
    · rfl
    · exact congrFun el 0
    · exact congrFun el 1
  · apply coords
    · rfl
    · change d.gamma (ξ z)*(r z/d.gamma (ξ z)) = _
      field_simp
    · rfl
    · exact congrFun er 0
    · exact congrFun er 1

theorem differential (reg : RegularSphericalData a b d) (A : Mat) (hx : ξ z ∈ J) (w : W5) :
    D (apply d A) z w =
    (v w,ξ w*deriv d.gamma (ξ z)*r z+d.gamma (ξ z)*r w,ξ w,row A 0 w,row A 1 w) := by
  have hg := (dif reg.smooth_gamma hx).comp_hasFDerivAt z ξ.hasFDerivAt
  have hd := v.hasFDerivAt.prodMk ((hg.mul r.hasFDerivAt).prodMk (ξ.hasFDerivAt.prodMk
    ((row A 0).hasFDerivAt.prodMk (row A 1).hasFDerivAt)))
  simp only [Pi.mul_apply,Function.comp_apply] at hd
  unfold D apply
  rw [hd.fderiv]
  simp [smul_eq_mul]
  ring

#print axioms apply_angles
#print axioms reversible
#print axioms differential
end PC3461.Section
end
