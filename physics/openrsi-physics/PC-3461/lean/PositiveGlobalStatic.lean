import SectionCoefficient

/-! A vanishing angular one-form is the static exceptional case for
either sign of Λ. The scalar determined by the horizon equation then
satisfies F Γ = constant. This uses no twist or nonzero-generator gauge. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace PC3461.PositiveGlobal
open Section PositiveReduction Polar

variable {a b Λ x : ℝ} {d : OrbitData} {β : ℝ → Vec}
local notation "J" => Ioo a b
local notation "I" => Icc a b

set_option maxHeartbeats 1400000 in
private theorem trace2 (h : RegularSphericalData a b d) (hx : x ∈ J) :
    let S := d.gramInverse x * d.gramDerivative x
    Matrix.trace (S * S) = (deriv d.determinant x / d.determinant x)^2 -
      2 * E d x / d.determinant x := by
  have h0 := (h.angular_positive x hx).2.ne'
  rw [det1 h hx]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
  simp [OrbitData.gramDerivative,
    OrbitData.gramInverse, OrbitData.gram, E]
  field_simp
  unfold OrbitData.determinant
  ring

variable (e : Equations Λ a b d β) (hz : ∀ x ∈ Ioo a b, β x = 0)
include e hz

theorem static_det (hx : x ∈ J) :
    deriv (deriv d.determinant) x =
      -(deriv d.gamma x / d.gamma x) * deriv d.determinant x - 4*Λ := by
  have h := e.regular
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have h1 := (dif h.smooth_gamma hx).fun_mul (dif2 (smoothD h) hx)
  have eq : (fun t => d.gamma t * deriv d.determinant t) =ᶠ[𝓝 x] Section.flux d a b := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [Section.flux,derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hh := h1.unique ((e.trace hx (hz x hx)).congr_of_eventuallyEq eq)
  linear_combination (norm := (field_simp; ring)) hh/d.gamma x

theorem static_energy (hx : x ∈ J) :
    E d x = d.determinant x * F d x/(d.gamma x)^2 - 2*Λ := by
  have h := e.regular
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hd := (h.angular_positive x hx).2.ne'
  have hu : deriv d.hRadial x = (-deriv (deriv d.gamma) x * d.gamma x -
      -deriv d.gamma x * deriv d.gamma x)/(d.gamma x)^2 :=
    (((dif2 h.smooth_gamma hx).neg).div (dif h.smooth_gamma hx) hg).deriv
  have hv := e.radial x hx
  rw [hu] at hv
  unfold OrbitData.ricciRadial OrbitData.hRadial at hv
  dsimp only at hv
  rw [trace2 h hx, iteratedDeriv_succ, iteratedDeriv_one, static_det e hz hx] at hv
  unfold F
  linear_combination (norm := (field_simp; ring)) 2*d.determinant x * hv

theorem static_entry (hx : x ∈ J) (i j : Fin 2) :
    Section.second d x i j = -(deriv d.gamma x/d.gamma x)*d.gramDerivative x i j -
      F d x/d.gamma x^2*d.gram x i j := by
  have he := e.entry hx i j
  rw [hz x hx,static_energy e hz hx] at he
  have hd := (e.regular.angular_positive x hx).2.ne'
  have hg := (e.regular.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  simp only [OrbitData.hRadial,Pi.zero_apply] at he
  linear_combination (norm := (field_simp; ring)) he/d.determinant x

theorem static_dE (hx : x ∈ J) :
    HasDerivAt (E d) (-2*deriv d.gamma x/d.gamma x*E d x -
      F d x/d.gamma x^2*deriv d.determinant x) x := by
  have h := e.regular
  have p := static_entry e hz hx 0 0
  have y := static_entry e hz hx 0 1
  have z := static_entry e hz hx 1 1
  simp [Section.second,OrbitData.gramDerivative,OrbitData.gram] at p y z
  refine (((dif2 h.smooth_g11 hx).fun_mul (dif2 h.smooth_g22 hx)).fun_sub
    ((dif2 h.smooth_g12 hx).fun_pow 2)).congr_deriv ?_
  rw [p,y,z,det1 h hx]
  unfold E
  ring

theorem static_third (hx : x ∈ J) :
    -deriv d.determinant x * F d x + 2*Λ*d.gamma x*deriv d.gamma x =
      d.determinant x * d.gamma x * deriv (deriv (deriv d.gamma)) x := by
  have h := e.regular
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have he : (fun t => d.gamma t ^ 2 * (E d t + 2*Λ)) =ᶠ[𝓝 x]
      (fun t => d.determinant t * F d t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have gt := (h.gamma_positive t (Ioo_subset_Icc_self ht)).ne'
    rw [static_energy e hz ht]; field_simp; ring
  have df : HasDerivAt (F d) (2*d.gamma x*deriv (deriv (deriv d.gamma)) x) x := by
    have g := h.smooth_gamma
    refine ((((dif g hx).const_mul 2).fun_mul (dif3 g hx)).fun_sub
      ((dif2 g hx).fun_pow 2)).congr_deriv ?_
    ring
  have lhs := ((dif h.smooth_gamma hx).fun_pow 2).fun_mul
    ((static_dE e hz hx).add_const (2*Λ))
  have rhs := (dif (smoothD h) hx).fun_mul df
  have eq := lhs.unique (rhs.congr_of_eventuallyEq he)
  linear_combination (norm := (field_simp; ring)) eq/2

def staticBase (Λ : ℝ) (d : OrbitData) (t : ℝ) :=
  (2*Λ*d.gamma t + deriv d.determinant t*deriv d.gamma t +
   d.determinant t*deriv (deriv d.gamma) t)/2

theorem static_deriv (hx : x ∈ J) : HasDerivAt (staticBase Λ d) 0 x := by
  have h := e.regular
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have g := dif h.smooth_gamma hx
  have sd := (g.const_mul (2*Λ)).fun_add ((dif2 (smoothD h) hx).fun_mul (dif2 h.smooth_gamma hx))
  refine ((sd.fun_add ((dif (smoothD h) hx).fun_mul (dif3 h.smooth_gamma hx))).div_const 2).congr_deriv ?_
  rw [static_det e hz hx]
  have he := static_third e hz hx
  unfold F at he
  linear_combination (norm := (field_simp; ring)) -he/(2*d.gamma x)

theorem static_constant :
    ∃ c : ℝ, ∀ x ∈ J, Section.coefficient Λ d β x * d.gamma x = c := by
  have h := e.regular
  obtain ⟨z,hz'⟩ := exists_between h.interval_nonempty
  refine ⟨staticBase Λ d z,?_⟩
  intro x hx
  have hd : DifferentiableOn ℝ (staticBase Λ d) J :=
    fun t ht => (static_deriv e hz ht).differentiableAt.differentiableWithinAt
  have h0 : EqOn (deriv (staticBase Λ d)) 0 J := fun _ ht => (static_deriv e hz ht).deriv
  rw [← isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd h0 hx hz']
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hu : deriv d.hRadial x = (-deriv (deriv d.gamma) x * d.gamma x -
      -deriv d.gamma x * deriv d.gamma x)/(d.gamma x)^2 :=
    (((dif2 h.smooth_gamma hx).neg).div (dif h.smooth_gamma hx) hg).deriv
  rw [split_coefficient h hx,hz x hx,zero_dotProduct,hu]
  unfold staticBase OrbitData.hRadial
  field_simp
  ring

#print axioms static_deriv
#print axioms static_constant
end PC3461.PositiveGlobal
