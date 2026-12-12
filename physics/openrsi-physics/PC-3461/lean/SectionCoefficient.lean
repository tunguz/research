import SectionTensor
import NormPull

/- Compute the Gaussian null coefficient directly from the horizon metric and one-form. -/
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

/-- The coefficient of r² dv² in Gaussian null coordinates. -/
def coefficient (Λ : ℝ) (d : OrbitData) (β : ℝ → Vec) (x : ℝ) :=
  (∑ i : Idx, ∑ j : Idx, inverse d x i j *
    (one d β x i * one d β x j - cov d β x i j))/2 + Λ

theorem split_coefficient (r : RegularSphericalData a b d) (hx : x ∈ J) :
    coefficient Λ d β x =
      (d.determinant x * d.hRadial x^2 + dotProduct (β x) (d.gramInverse x *ᵥ β x) -
        (d.determinant x * deriv d.hRadial x +
         deriv d.determinant x * d.hRadial x)) / 2 + Λ := by
  have h0 := (r.angular_positive x hx).2.ne'
  simp only [coefficient,Fintype.sum_option,inverse,one,Option.elim_none,Option.elim_some,
    zero_mul,Fin.sum_univ_two,cov_radial r hx,cov_angular r hx,Matrix.mulVec_apply_eq_sum,
    dotProduct]
  rw [det1 r hx]
  simp [OrbitData.gramInverse,OrbitData.gramDerivative,OrbitData.gram]
  field_simp
  ring

variable {M : Mat}

theorem angular_norm (r : RegularSphericalData a b d) (hx : x ∈ J)
    (he : generator d β x = M.col 0) :
    dotProduct (β x) (d.gramInverse x *ᵥ β x) = (change M d).g11 x / d.gamma x^2 := by
  have hg := (r.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hf := field r hx β
  rw [he] at hf
  have h : (change M d).g11 x = dotProduct (M.col 0) (d.gram x *ᵥ M.col 0) := by
    change (change M d).gram x 0 0 = _
    rw [Polar.gram]
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.col,dotProduct,Matrix.mulVec_apply_eq_sum]
    ring
  rw [h,hf,← he,generator,dotProduct_smul,smul_dotProduct,dotProduct_comm (β x)]
  simp only [smul_eq_mul]
  field_simp

theorem base_term (p : Norm.Frame Λ a b d) (hx : x ∈ J) :
    deriv d.determinant x * deriv d.gamma x + d.determinant x * deriv (deriv d.gamma) x =
      d.g11 x / d.gamma x - 2 * p.c - 2 * Λ * d.gamma x := by
  have r := p.reg
  have eq : (fun y => Q d y * (deriv d.gamma y / d.gamma y)) =ᶠ[𝓝 x]
      (fun y => d.determinant y * deriv d.gamma y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have h0 := (r.gamma_positive y (Ioo_subset_Icc_self hy)).ne'
    unfold Q
    field_simp
  exact ((dif (smoothD r) hx).fun_mul (dif2 r.smooth_gamma hx)).unique
    ((p.data.u x hx).congr_of_eventuallyEq eq.symm)

theorem recover_coefficient (r : RegularSphericalData a b d) (hm : M.det=1)
    (p : Norm.Frame Λ a b (change M d)) (hx : x ∈ J)
    (he : generator d β x = M.col 0) :
    coefficient Λ d β x = (change M d).g11 x / d.gamma x^2 - p.c / d.gamma x := by
  have hg := (r.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have ht := base_term p hx
  rw [determinant hm,show (change M d).gamma = d.gamma from rfl] at ht
  have hd : deriv d.hRadial x = (-deriv (deriv d.gamma) x * d.gamma x -
      -deriv d.gamma x * deriv d.gamma x)/(d.gamma x)^2 :=
    (((dif2 r.smooth_gamma hx).neg).div (dif r.smooth_gamma hx) hg).deriv
  rw [split_coefficient r hx,angular_norm r hx he,hd]
  unfold OrbitData.hRadial
  linear_combination (norm := (field_simp; ring)) ht / (2*d.gamma x)

#print axioms split_coefficient
#print axioms angular_norm
#print axioms base_term
#print axioms recover_coefficient
end PC3461.Section
end
