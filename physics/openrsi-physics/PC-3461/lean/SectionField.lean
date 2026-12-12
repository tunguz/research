import PolarBasis
import PositiveReduction

/- Mixed horizon equations and the intrinsic angular generator. No component of the angular covector is chosen in advance. -/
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

/-- Invariant data before choosing the basis of the two Killing fields. -/
structure Equations (Λ a b : ℝ) (d : OrbitData) (β : ℝ → Vec) : Prop where
  regular : RegularSphericalData a b d
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun x => β x i) (Icc a b)
  radial : ∀ x ∈ Ioo a b, d.ricciRadial x =
    d.hRadial x ^ 2 / 2 - deriv d.hRadial x -
      deriv d.determinant x * d.hRadial x / (2 * d.determinant x) + Λ / d.determinant x
  mixed : ∀ x ∈ Ioo a b, ∀ i : Fin 2, deriv (fun y => β y i) x =
    (d.gramDerivative x *ᵥ (d.gramInverse x *ᵥ β x)) i + d.hRadial x * β x i
  angular : ∀ x ∈ Ioo a b, ∀ i j : Fin 2, d.ricciAngular x i j =
    β x i * β x j / 2 - d.determinant x * d.hRadial x *
      d.gramDerivative x i j / 2 + Λ * d.gram x i j

def generator (d : OrbitData) (β : ℝ → Vec) (x : ℝ) : Vec :=
  d.gamma x • (d.gramInverse x *ᵥ β x)

theorem left_inverse (r : RegularSphericalData a b d) (hx : x ∈ J) :
    d.gramInverse x * d.gram x = 1 := by
  have h := (r.angular_positive x hx).2.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OrbitData.gramInverse,OrbitData.gram,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> unfold OrbitData.determinant <;> ring

theorem right_inverse (r : RegularSphericalData a b d) (hx : x ∈ J) :
    d.gram x * d.gramInverse x = 1 :=
  mul_eq_one_comm.mp (left_inverse r hx)

theorem field (r : RegularSphericalData a b d) (hx : x ∈ J) (β : ℝ → Vec) :
    d.gram x *ᵥ generator d β x = d.gamma x • β x := by
  rw [generator, mulVec_smul, mulVec_mulVec, right_inverse r hx, one_mulVec]

private theorem difgen (r : RegularSphericalData a b d)
    (s : ∀ i, ContDiffOn ℝ ∞ (fun x => β x i) I) (hx : x ∈ J) (i : Fin 2) :
    HasDerivAt (fun y => generator d β y i) (deriv (fun y => generator d β y i) x) x := by
  have hz := (r.angular_positive x hx).2.ne'
  have h := (dif (smoothD r) hx).differentiableAt.inv hz
  have h1 := (dif r.smooth_g11 hx).differentiableAt
  have h2 := (dif r.smooth_g12 hx).differentiableAt
  have h3 := (dif r.smooth_g22 hx).differentiableAt
  have h4 := (dif r.smooth_gamma hx).differentiableAt
  have h5 := (dif (s 0) hx).differentiableAt
  have h6 := (dif (s 1) hx).differentiableAt
  apply DifferentiableAt.hasDerivAt
  simp only [generator,OrbitData.gramInverse,Matrix.mulVec_apply_eq_sum,
    Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply]
  fin_cases i
  · exact h4.mul (((h.mul h3).mul h5).add ((h.mul h2.neg).mul h6))
  · exact h4.mul (((h.mul h2.neg).mul h5).add ((h.mul h1).mul h6))

theorem gram_deriv (r : RegularSphericalData a b d) (hx : x ∈ J) (i j : Fin 2) :
    HasDerivAt (fun y => d.gram y i j) (d.gramDerivative x i j) x := by
  fin_cases i <;> fin_cases j
  · exact dif r.smooth_g11 hx
  · exact dif r.smooth_g12 hx
  · exact dif r.smooth_g12 hx
  · exact dif r.smooth_g22 hx

theorem Equations.constant (e : Equations Λ a b d β) (hx : x ∈ J) (i : Fin 2) :
    deriv (fun y => generator d β y i) x = 0 := by
  let v : Vec := fun j => deriv (fun y => generator d β y j) x
  have eq : d.gram x *ᵥ v = 0 := by
    ext j
    have hv : (fun y => (d.gram y *ᵥ generator d β y) j) =ᶠ[𝓝 x]
        (fun y => d.gamma y * β y j) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [field e.regular hy]
      rfl
    have hi (k) := (gram_deriv e.regular hx j k).fun_mul (difgen e.regular e.smooth hx k)
    have hk := (dif e.regular.smooth_gamma hx).fun_mul (dif (e.smooth j) hx)
    simp only [Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two] at hv
    have hm := ((hi 0).fun_add (hi 1)).unique (hk.congr_of_eventuallyEq hv)
    rw [e.mixed x hx j] at hm
    have hg := (e.regular.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
    simp only [v,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two,generator,Pi.zero_apply,
      Pi.smul_apply,smul_eq_mul,OrbitData.hRadial] at hm ⊢
    linear_combination (norm := (field_simp; ring)) hm
  have z := congrArg (fun t => d.gramInverse x *ᵥ t) eq
  rw [mulVec_mulVec, left_inverse e.regular hx, one_mulVec, mulVec_zero] at z
  exact congrFun z i

theorem Equations.integrate (e : Equations Λ a b d β) :
    ∃ w : Vec, (∀ x ∈ J, generator d β x = w) ∧
      ∀ x ∈ I, d.gram x *ᵥ w = d.gamma x • β x := by
  obtain ⟨z,hz⟩ := exists_between e.regular.interval_nonempty
  have c (y) (hy : y ∈ J) : generator d β y = generator d β z := by
    ext i
    have hd : DifferentiableOn ℝ (fun x => generator d β x i) J :=
      fun x hx => (difgen e.regular e.smooth hx i).differentiableAt.differentiableWithinAt
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd
      (fun x hx => e.constant hx i) hy hz
  refine ⟨generator d β z,c,fun y hy => ?_⟩
  ext i
  have eq : EqOn (fun t => (d.gram t *ᵥ generator d β z) i)
      (fun t => d.gamma t * β t i) J := by
    intro t ht
    dsimp only
    rw [← c t ht,field e.regular ht]
    rfl
  have hc : ContinuousOn (fun t => (d.gram t *ᵥ generator d β z) i) I := by
    have h1 := e.regular.smooth_g11.continuousOn
    have h2 := e.regular.smooth_g12.continuousOn
    have h3 := e.regular.smooth_g22.continuousOn
    fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two,OrbitData.gram] <;> fun_prop
  exact eq.of_subset_closure hc
    (e.regular.smooth_gamma.continuousOn.mul (e.smooth i).continuousOn) Ioo_subset_Icc_self
    (by rw [closure_Ioo e.regular.interval_nonempty.ne]) hy

#print axioms left_inverse
#print axioms field
#print axioms Equations.constant
#print axioms Equations.integrate
end PC3461.Section
end
