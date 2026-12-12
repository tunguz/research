import Comparison

/- Necessary equations from the original matrix data. D is the Gram
determinant, E is the determinant of the derivative matrix, and F is
2 G G'' - (G')². No inverse of an individual angular entry is used. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.PositiveReduction

variable {a b Λ x : ℝ} {d : OrbitData}
local notation "J" => Ioo a b
local notation "I" => Icc a b

def E (d : OrbitData) (x : ℝ) :=
  deriv d.g11 x * deriv d.g22 x - (deriv d.g12 x)^2

def F (d : OrbitData) (x : ℝ) :=
  2*d.gamma x*deriv (deriv d.gamma) x - (deriv d.gamma x)^2

def Q (d : OrbitData) (x : ℝ) := d.gamma x * d.determinant x

theorem smoothD (h : RegularSphericalData a b d) : ContDiffOn ℝ ∞ d.determinant I :=
  (h.smooth_g11.mul h.smooth_g22).sub (h.smooth_g12.pow 2)

theorem dif {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f I) (hx : x ∈ J) :
    HasDerivAt f (deriv f x) x :=
  ((h.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by simp)).hasDerivAt

theorem dif2 {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f I) (hx : x ∈ J) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have h₁ : ContDiffOn ℝ ∞ (deriv f) J :=
    (h.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by simp)
  exact ((h₁.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem dif3 {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f I) (hx : x ∈ J) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x := by
  have h₁ : ContDiffOn ℝ ∞ (deriv f) J :=
    (h.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by simp)
  have h₂ : ContDiffOn ℝ ∞ (deriv (deriv f)) J :=
    h₁.deriv_of_isOpen isOpen_Ioo (by simp)
  exact ((h₂.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem det1 (h : RegularSphericalData a b d) (hx : x ∈ J) :
    deriv d.determinant x = deriv d.g11 x*d.g22 x + d.g11 x*deriv d.g22 x -
      2*d.g12 x*deriv d.g12 x := by
  have hp := dif h.smooth_g11 hx
  have hy := dif h.smooth_g12 hx
  have hz := dif h.smooth_g22 hx
  apply HasDerivAt.deriv
  refine ((hp.fun_mul hz).sub (hy.fun_pow 2)).congr_deriv ?_
  norm_num

private theorem det2 (h : RegularSphericalData a b d) (hx : x ∈ J) :
    deriv (deriv d.determinant) x = deriv (deriv d.g11) x*d.g22 x +
      d.g11 x*deriv (deriv d.g22) x - 2*d.g12 x*deriv (deriv d.g12) x + 2*E d x := by
  have hp := dif h.smooth_g11 hx
  have hy := dif h.smooth_g12 hx
  have hz := dif h.smooth_g22 hx
  have hp' := dif2 h.smooth_g11 hx
  have hy' := dif2 h.smooth_g12 hx
  have hz' := dif2 h.smooth_g22 hx
  have hd := ((hp'.fun_mul hz).fun_add (hp.fun_mul hz')).fun_sub ((hy.const_mul 2).fun_mul hy')
  apply HasDerivAt.deriv
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp [E]; ring
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using det1 h ht

/- Cayley-Hamilton in the original basis with no division by g11. -/
set_option maxHeartbeats 1800000 in
private theorem sandwich (h : RegularSphericalData a b d) (hx : x ∈ J) (i j : Fin 2) :
    d.determinant x * (d.gramDerivative x * d.gramInverse x * d.gramDerivative x) i j =
    deriv d.determinant x * d.gramDerivative x i j - E d x * d.gram x i j := by
  have h0 := (h.angular_positive x hx).2.ne'
  rw [det1 h hx]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, OrbitData.gramDerivative,
      OrbitData.gramInverse, OrbitData.gram, E] <;> field_simp <;> ring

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

private theorem angular (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) (i j : Fin 2) :
    d.determinant x * deriv (fun y => d.gramDerivative y i j) x =
      -(deriv d.gamma x / d.gamma x)*d.determinant x*d.gramDerivative x i j -
      (E d x+2*Λ)*d.gram x i j - d.gram x i 0 * d.gram x j 0 / (d.gamma x)^2 := by
  have hd : HasDerivAt (fun y => d.gramDerivative y i j)
      (deriv (fun y => d.gramDerivative y i j) x) x := by
    fin_cases i <;> fin_cases j
    · exact dif2 h.smooth_g11 hx
    · exact dif2 h.smooth_g12 hx
    · exact dif2 h.smooth_g12 hx
    · exact dif2 h.smooth_g22 hx
  have hv := v.angular x hx i j
  unfold OrbitData.ricciAngular OrbitData.hAngular OrbitData.hRadial at hv
  rw [((dif (smoothD h) hx).fun_mul hd).deriv] at hv
  have hs := sandwich h hx i j
  rw [div_mul_eq_mul_div, div_mul_div_comm, ← sq, mul_div_assoc] at hv
  linear_combination -2 * hv + hs

/- The angular trace yields D''. -/
private theorem secondD (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) :
    deriv (deriv d.determinant) x =
      -(deriv d.gamma x/d.gamma x)*deriv d.determinant x - d.g11 x/(d.gamma x)^2 - 4*Λ := by
  have p := angular h v hx 0 0
  have y := angular h v hx 0 1
  have z := angular h v hx 1 1
  simp [OrbitData.gramDerivative, OrbitData.gram] at p y z
  rw [det2 h hx, det1 h hx]
  apply mul_left_cancel₀ (h.angular_positive x hx).2.ne'
  have g := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  unfold OrbitData.determinant E at *
  linear_combination (norm := (field_simp; ring)) d.g22 x * p + d.g11 x * z - 2*d.g12 x * y

theorem energy (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) :
    E d x = (d.determinant x * F d x - d.g11 x)/(d.gamma x)^2 - 2*Λ := by
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hd := (h.angular_positive x hx).2.ne'
  have hu : deriv d.hRadial x = (-deriv (deriv d.gamma) x * d.gamma x -
      -deriv d.gamma x * deriv d.gamma x)/(d.gamma x)^2 :=
    (((dif2 h.smooth_gamma hx).neg).div (dif h.smooth_gamma hx) hg).deriv
  have hv := v.radial x hx
  rw [hu] at hv
  unfold OrbitData.ricciRadial OrbitData.hRadial at hv
  dsimp only at hv
  rw [trace2 h hx, iteratedDeriv_succ, iteratedDeriv_one, secondD h v hx] at hv
  unfold F
  linear_combination (norm := (field_simp; ring)) 2*d.determinant x * hv

/- Three regular equations for the individual entries of the Gram matrix. -/
private theorem entries (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) :
    deriv (deriv d.g11) x = -(deriv d.gamma x/d.gamma x)*deriv d.g11 x -
      (F d x/d.gamma x^2)*d.g11 x ∧
    deriv (deriv d.g12) x = -(deriv d.gamma x/d.gamma x)*deriv d.g12 x -
      (F d x/d.gamma x^2)*d.g12 x ∧
    deriv (deriv d.g22) x = -(deriv d.gamma x/d.gamma x)*deriv d.g22 x -
      (F d x/d.gamma x^2)*d.g22 x + 1/d.gamma x^2 := by
  have p := angular h v hx 0 0
  have y := angular h v hx 0 1
  have z := angular h v hx 1 1
  simp [OrbitData.gramDerivative, OrbitData.gram, energy h v hx] at p y z
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hd := (h.angular_positive x hx).2.ne'
  refine ⟨mul_left_cancel₀ hd ?_, mul_left_cancel₀ hd ?_, mul_left_cancel₀ hd ?_⟩
  · rw [p]; field_simp; ring
  · rw [y]; field_simp; ring
  · rw [z]; unfold OrbitData.determinant; field_simp; ring


theorem entryP (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (x : ℝ) (hx : x ∈ J) :
    deriv (deriv d.g11) x = -(deriv d.gamma x/d.gamma x)*deriv d.g11 x -
      (F d x/d.gamma x^2)*d.g11 x := (entries h v hx).1

theorem entryY (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (x : ℝ) (hx : x ∈ J) :
    deriv (deriv d.g12) x = -(deriv d.gamma x/d.gamma x)*deriv d.g12 x -
      (F d x/d.gamma x^2)*d.g12 x := (entries h v hx).2.1

private theorem dE (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) :
    HasDerivAt (E d) (-2*deriv d.gamma x/d.gamma x*E d x -
      F d x/d.gamma x^2*deriv d.determinant x + deriv d.g11 x/d.gamma x^2) x := by
  obtain ⟨p,y,z⟩ := entries h v hx
  refine (((dif2 h.smooth_g11 hx).fun_mul (dif2 h.smooth_g22 hx)).fun_sub
    ((dif2 h.smooth_g12 hx).fun_pow 2)).congr_deriv ?_
  rw [p,y,z,det1 h hx]
  unfold E
  ring

private theorem dF (h : RegularSphericalData a b d) (hx : x ∈ J) :
    HasDerivAt (F d) (2*d.gamma x*deriv (deriv (deriv d.gamma)) x) x := by
  have g := h.smooth_gamma
  refine ((((dif g hx).const_mul 2).fun_mul (dif3 g hx)).fun_sub
    ((dif2 g hx).fun_pow 2)).congr_deriv ?_
  ring

def B (Λ : ℝ) (d : OrbitData) (x : ℝ) :=
  deriv d.g11 x - deriv d.determinant x * F d x + 2*Λ*d.gamma x*deriv d.gamma x

/-- Differentiate the polynomial form of the energy identity. -/
private theorem third (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) :
    B Λ d x = d.determinant x * d.gamma x * deriv (deriv (deriv d.gamma)) x := by
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have he : (fun t => d.gamma t ^ 2 * (E d t + 2*Λ) + d.g11 t) =ᶠ[𝓝 x]
      (fun t => d.determinant t * F d t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have gt := (h.gamma_positive t (Ioo_subset_Icc_self ht)).ne'
    rw [energy h v ht]; field_simp; ring
  have lhs := (((dif h.smooth_gamma hx).fun_pow 2).fun_mul
    ((dE h v hx).add_const (2*Λ))).fun_add (dif h.smooth_g11 hx)
  have rhs := (dif (smoothD h) hx).fun_mul (dF h hx)
  have eq := lhs.unique (rhs.congr_of_eventuallyEq he)
  unfold B
  linear_combination (norm := (field_simp; ring)) eq/2

private theorem dB (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) :
    HasDerivAt (B Λ d)
      (-(deriv d.gamma x/d.gamma x)*deriv d.g11 x - F d x/d.gamma x^2*d.g11 x -
       ((-(deriv d.gamma x/d.gamma x)*deriv d.determinant x - d.g11 x/(d.gamma x)^2 - 4*Λ) *
        F d x + deriv d.determinant x*(2*d.gamma x*deriv (deriv (deriv d.gamma)) x)) +
       2*Λ*(deriv d.gamma x^2 + d.gamma x*deriv (deriv d.gamma) x)) x := by
  refine (((dif2 h.smooth_g11 hx).fun_sub ((dif2 (smoothD h) hx).fun_mul (dF h hx))).fun_add
    (((dif h.smooth_gamma hx).const_mul (2*Λ)).fun_mul (dif2 h.smooth_gamma hx))).congr_deriv ?_
  rw [entryP h v x hx, secondD h v hx]
  ring


private theorem third_eq (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) :
    deriv (deriv (deriv d.gamma)) x = B Λ d x / (d.determinant x * d.gamma x) := by
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hd := (h.angular_positive x hx).2.ne'
  rw [third h v hx]
  field_simp

set_option maxHeartbeats 1500000 in
/-- The scalar equation follows from the original matrix equations for
either sign, without assuming the existence of a nonzero twist constant. -/
theorem flux (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (x : ℝ) (hx : x ∈ J) :
    HasDerivAt (fun t => Q d t^3 * iteratedDeriv 3 d.gamma t / d.gamma t)
      (10*Λ*Q d x^2*iteratedDeriv 2 d.gamma x) x := by
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hd := (h.angular_positive x hx).2.ne'
  have left := (dif h.smooth_gamma hx).fun_mul ((dif (smoothD h) hx).fun_pow 2)
  refine ((left.fun_mul (dB h v hx)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [third_eq h v hx, iteratedDeriv_succ, iteratedDeriv_one]
    unfold Q B F
    field_simp
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have gt := (h.gamma_positive t (Ioo_subset_Icc_self ht)).ne'
    rw [third h v ht, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    unfold Q
    field_simp

/-- The positive sign of the registered challenge, starting at OrbitData. -/
theorem positive_affine (hl : 0 < Λ) (h : RegularSphericalData a b d)
    (v : VacuumEquations Λ a b d) :
    ∃ m s : ℝ, EqOn d.gamma (fun t => m+s*t) I := by
  apply reduced_affine_of_positive (Q := Q d) h.interval_nonempty hl h.smooth_gamma
    (h.smooth_gamma.continuousOn.mul (smoothD h).continuousOn) h.gamma_positive
    _ _ _ (flux h v)
  · exact fun t ht => mul_pos (h.gamma_positive t (Ioo_subset_Icc_self ht))
      (h.angular_positive t ht).2
  · simp [Q, h.determinant_zero.1]
  · simp [Q, h.determinant_zero.2]

/-- Signed base constant. -/
def C (Λ : ℝ) (d : OrbitData) (t : ℝ) :=
  (d.g11 t/d.gamma t - 2*Λ*d.gamma t - deriv d.determinant t*deriv d.gamma t -
   d.determinant t*deriv (deriv d.gamma) t)/2

private theorem constC (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) : HasDerivAt (C Λ d) 0 x := by
  have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hd := (h.angular_positive x hx).2.ne'
  have g := dif h.smooth_gamma hx
  have fd := ((dif h.smooth_g11 hx).fun_div g hg).fun_sub (g.const_mul (2*Λ))
  have sd := fd.fun_sub ((dif2 (smoothD h) hx).fun_mul (dif2 h.smooth_gamma hx))
  refine ((sd.fun_sub ((dif (smoothD h) hx).fun_mul (dif3 h.smooth_gamma hx))).div_const 2).congr_deriv ?_
  rw [secondD h v hx, third_eq h v hx]
  unfold B F
  field_simp
  ring

theorem base (h : RegularSphericalData a b d) (v : VacuumEquations Λ a b d) :
    ∃ c : ℝ, (∀ x ∈ J, HasDerivAt (deriv (fun y => d.gamma y * d.determinant y))
      (-2*c - 6*Λ*d.gamma x) x) ∧
    (∀ x ∈ J, d.g11 x = d.gamma x * (2*c + 2*Λ*d.gamma x +
      deriv d.determinant x*deriv d.gamma x + d.determinant x*deriv (deriv d.gamma) x)) := by
  obtain ⟨z, hz⟩ := exists_between h.interval_nonempty
  have eq (x : ℝ) (hx : x ∈ J) : C Λ d x = C Λ d z := by
    have hd : DifferentiableOn ℝ (C Λ d) J :=
      fun t ht => (constC h v ht).differentiableAt.differentiableWithinAt
    have h0 : EqOn (deriv (C Λ d)) 0 J := fun _ ht => (constC h v ht).deriv
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd h0 hx hz
  refine ⟨C Λ d z, ?_, ?_⟩
  · intro x hx
    have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
    have hd := (dif2 h.smooth_gamma hx).fun_mul (dif (smoothD h) hx)
    have hs := (dif h.smooth_gamma hx).fun_mul (dif2 (smoothD h) hx)
    refine ((hd.fun_add hs).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [secondD h v hx, ← eq x hx]
      unfold C
      field_simp
      ring
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact ((dif h.smooth_gamma ht).fun_mul (dif (smoothD h) ht)).deriv
  · intro x hx
    have hg := (h.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
    rw [← eq x hx]
    unfold C
    field_simp
    ring

#print axioms energy
#print axioms entryP
#print axioms entryY
#print axioms flux
#print axioms positive_affine
#print axioms base

end PC3461.PositiveReduction
end
