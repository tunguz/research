import Comparison

/- Conservation of the weighted Wronskian of the first Gram column.
   This part of the reduction holds for either sign of Lambda. -/
open Set BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
noncomputable section

namespace PC3461.PositiveTwist

variable {a b x : ℝ} {d : OrbitData}

def twist (d : OrbitData) (x : ℝ) : ℝ :=
  d.gamma x * (d.g11 x * deriv d.g12 x - d.g12 x * deriv d.g11 x)

private theorem firstAt {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt f (deriv f x) x :=
  ((h.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by simp)).hasDerivAt

private theorem secondAt {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have hd : ContDiffAt ℝ ∞ (deriv f) x :=
    (h.contDiffAt (Icc_mem_nhds hx.1 hx.2)).derivWithin (by simp)
  exact (hd.differentiableAt (by simp)).hasDerivAt

/-- The shared second-order equation for P,Y conserves G (P Y' - Y P').
No endpoint division and no positivity assumption on the twist are needed. -/
theorem twist_conserved (reg : RegularSphericalData a b d)
    (hP : ∀ x ∈ Ioo a b, deriv (deriv d.g11) x =
      -(deriv d.gamma x / d.gamma x) * deriv d.g11 x -
      ((2 * d.gamma x * deriv (deriv d.gamma) x - (deriv d.gamma x)^2) / d.gamma x^2) * d.g11 x)
    (hY : ∀ x ∈ Ioo a b, deriv (deriv d.g12) x =
      -(deriv d.gamma x / d.gamma x) * deriv d.g12 x -
      ((2 * d.gamma x * deriv (deriv d.gamma) x - (deriv d.gamma x)^2) / d.gamma x^2) * d.g12 x) :
    ∃ k : ℝ, ∀ x ∈ Ioo a b, twist d x = k := by
  have hzero (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (twist d) 0 x := by
    have hp := (firstAt reg.smooth_g11 hx).fun_mul (secondAt reg.smooth_g12 hx)
    have hy := (firstAt reg.smooth_g12 hx).fun_mul (secondAt reg.smooth_g11 hx)
    refine ((firstAt reg.smooth_gamma hx).fun_mul (hp.fun_sub hy)).congr_deriv ?_
    rw [hP x hx, hY x hx]
    have hg := (reg.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
    field_simp
    ring
  have hd : DifferentiableOn ℝ (twist d) (Ioo a b) :=
    fun t ht => (hzero t ht).differentiableAt.differentiableWithinAt
  have he : EqOn (deriv (twist d)) 0 (Ioo a b) := fun t ht => (hzero t ht).deriv
  obtain ⟨z, hz⟩ := exists_between reg.interval_nonempty
  exact ⟨twist d z, fun _ hx =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd he hx hz⟩

/-- Recover the angular shear by a single quadrature on the open interval. -/
theorem omega_deriv (reg : RegularSphericalData a b d) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => d.g12 y / d.g11 y) (twist d x / (d.gamma x * d.g11 x ^ 2)) x := by
  have hp := (reg.angular_positive x hx).1.ne'
  have hg := (reg.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  refine ((firstAt reg.smooth_g12 hx).fun_div (firstAt reg.smooth_g11 hx) hp).congr_deriv ?_
  unfold twist
  field_simp

/-- An identity in the two Gram determinants D=det(H), E=det(H').
It does not use any field equations. -/
theorem twist_sq (reg : RegularSphericalData a b d) (hx : x ∈ Ioo a b) :
    twist d x ^ 2 = (d.gamma x)^2 *
      (d.g11 x * deriv d.g11 x * deriv d.determinant x - d.determinant x * (deriv d.g11 x)^2 -
       (d.g11 x)^2 * (deriv d.g11 x * deriv d.g22 x - (deriv d.g12 x)^2)) := by
  have hd := ((firstAt reg.smooth_g11 hx).fun_mul (firstAt reg.smooth_g22 hx)).fun_sub
    ((firstAt reg.smooth_g12 hx).fun_pow 2)
  unfold twist OrbitData.determinant
  rw [hd.deriv]
  ring

#print axioms twist_conserved
#print axioms omega_deriv
#print axioms twist_sq

end PC3461.PositiveTwist
end
