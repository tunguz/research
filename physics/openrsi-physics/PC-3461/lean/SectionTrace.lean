import SectionField

/- The angular trace rules out a vanishing generator using the two one-sided slopes. -/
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

def second (d : OrbitData) (x : ℝ) : Mat :=
  fun i j => deriv (fun y => d.gramDerivative y i j) x

theorem gram_second (r : RegularSphericalData a b d) (hx : x ∈ J) (i j : Fin 2) :
    HasDerivAt (fun y => d.gramDerivative y i j) (second d x i j) x := by
  fin_cases i <;> fin_cases j
  · exact dif2 r.smooth_g11 hx
  · exact dif2 r.smooth_g12 hx
  · exact dif2 r.smooth_g12 hx
  · exact dif2 r.smooth_g22 hx

theorem gram_ricci (r : RegularSphericalData a b d) (hx : x ∈ J) (i j : Fin 2) :
    d.ricciAngular x i j =
      -(d.determinant x * second d x i j + E d x * d.gram x i j) / 2 := by
  have hs : d.determinant x *
      (d.gramDerivative x * d.gramInverse x * d.gramDerivative x) i j =
      deriv d.determinant x * d.gramDerivative x i j - E d x * d.gram x i j := by
    have h0 := (r.angular_positive x hx).2.ne'
    rw [det1 r hx]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, OrbitData.gramDerivative,
        OrbitData.gramInverse, OrbitData.gram, E] <;> field_simp <;> ring
  unfold OrbitData.ricciAngular
  rw [((dif (smoothD r) hx).fun_mul (gram_second r hx i j)).deriv]
  linear_combination hs / 2

theorem Equations.entry (e : Equations Λ a b d β) (hx : x ∈ J) (i j : Fin 2) :
    d.determinant x * second d x i j =
      d.determinant x * d.hRadial x * d.gramDerivative x i j -
      (E d x + 2*Λ) * d.gram x i j - β x i * β x j := by
  have h := e.angular x hx i j
  rw [gram_ricci e.regular hx] at h
  linear_combination -2 * h

theorem second_det (r : RegularSphericalData a b d) (hx : x ∈ J) :
    deriv (deriv d.determinant) x = second d x 0 0 * d.g22 x +
      d.g11 x * second d x 1 1 - 2 * d.g12 x * second d x 0 1 + 2 * E d x := by
  have hp := dif r.smooth_g11 hx
  have hy := dif r.smooth_g12 hx
  have hz := dif r.smooth_g22 hx
  have hp' := dif2 r.smooth_g11 hx
  have hy' := dif2 r.smooth_g12 hx
  have hz' := dif2 r.smooth_g22 hx
  apply HasDerivAt.deriv
  have hd := ((hp'.fun_mul hz).fun_add (hp.fun_mul hz')).fun_sub ((hy.const_mul 2).fun_mul hy')
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp [second,OrbitData.gramDerivative,OrbitData.gram,E]
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using det1 r ht

def flux (d : OrbitData) (a b x : ℝ) := d.gamma x * derivWithin d.determinant (Icc a b) x

theorem Equations.trace (e : Equations Λ a b d β) (hx : x ∈ J) (hz : β x = 0) :
    HasDerivAt (flux d a b) (-4*Λ*d.gamma x) x := by
  have r := e.regular
  refine (((dif r.smooth_gamma hx).fun_mul (dif2 (smoothD r) hx)).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · have p := e.entry hx 0 0
    have y := e.entry hx 0 1
    have z := e.entry hx 1 1
    simp [hz, OrbitData.gramDerivative, OrbitData.gram,OrbitData.hRadial] at p y z
    rw [second_det r hx, det1 r hx]
    apply mul_left_cancel₀ (r.angular_positive x hx).2.ne'
    have g := (r.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
    unfold OrbitData.determinant at p y z ⊢
    linear_combination (norm := (field_simp; ring))
      d.gamma x * d.g22 x * p + d.gamma x * d.g11 x * z - 2*d.gamma x * d.g12 x * y
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp only [flux,derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]

theorem Equations.nonzero (e : Equations Λ a b d β) (hl : Λ < 0) :
    ∃ w : Vec, w ≠ 0 ∧ (∀ x ∈ J, generator d β x = w) ∧
      ∀ x ∈ I, d.gram x *ᵥ w = d.gamma x • β x := by
  obtain ⟨w,c,f⟩ := e.integrate
  refine ⟨w,?_,c,f⟩
  intro hw
  have r := e.regular
  have hab := r.interval_nonempty
  have ha : a ∈ I := left_mem_Icc.mpr hab.le
  have hb : b ∈ I := right_mem_Icc.mpr hab.le
  have cl : 0 < flux d a b a := mul_pos (r.gamma_positive a ha) r.simple_zeros.1
  have cr : flux d a b b < 0 := mul_neg_of_pos_of_neg (r.gamma_positive b hb) r.simple_zeros.2
  have ct : ContinuousOn (flux d a b) I := r.smooth_gamma.continuousOn.mul
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mp (smoothD r)).2.continuousOn
  have dh (x : ℝ) (hx : x ∈ J) : HasDerivAt (flux d a b) (-4*Λ*d.gamma x) x := by
    have he := (f x (Ioo_subset_Icc_self hx)).symm
    rw [hw, mulVec_zero] at he
    exact e.trace hx ((smul_eq_zero.mp he).resolve_left
      (r.gamma_positive x (Ioo_subset_Icc_self hx)).ne')
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (flux d a b) (fun y => -4*Λ*d.gamma y) hab ct dh
  have hp := mul_pos (mul_pos_of_neg_of_neg (by norm_num : (-4 : ℝ)<0) hl)
    (r.gamma_positive t (Ioo_subset_Icc_self ht))
  rw [he] at hp
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (cr.le.trans cl.le)) (sub_nonneg.mpr hab.le))) hp

#print axioms gram_ricci
#print axioms Equations.entry
#print axioms Equations.trace
#print axioms Equations.nonzero
end PC3461.Section
end
