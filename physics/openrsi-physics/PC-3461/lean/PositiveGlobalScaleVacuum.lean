import PositiveGlobalScaleData

/-! Covariance of the registered vacuum equations under the volume
normalization. These transformations apply for either sign of Λ. -/
open Set Matrix BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace PC3461.PositiveGlobal

variable {b Λ : ℝ} {d : OrbitData}

def factor (b : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 else (half b)⁻¹

theorem fac_ne (hb : 0 < b) (i : Fin 2) : factor b i ≠ 0 := by
  have := half_pos hb
  unfold factor
  split <;> positivity

theorem deriv_back (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y => f (back b y)) x = half b * deriv f (back b x) := by
  exact (deriv_comp_add_const (fun t => f (half b * t)) 1 x).trans
    (deriv_comp_mul_left (half b) f (x+1))

theorem gram_change (b : ℝ) (d : OrbitData) (x : ℝ) (i j : Fin 2) :
    (resize b d).gram x i j = factor b i * factor b j * d.gram (back b x) i j := by
  fin_cases i <;> fin_cases j <;> simp [OrbitData.gram,resize,factor,pow_two]

theorem inv_change (hb : 0 < b) (d : OrbitData) (x : ℝ) (i j : Fin 2) :
    (resize b d).gramInverse x i j =
      (factor b i * factor b j)⁻¹ * d.gramInverse (back b x) i j := by
  have hn := (half_pos hb).ne'
  unfold OrbitData.gramInverse
  rw [det_change]
  fin_cases i <;> fin_cases j <;> simp [resize,factor] <;> field_simp

theorem dot_change (b : ℝ) (d : OrbitData) (x : ℝ) (i j : Fin 2) :
    (resize b d).gramDerivative x i j =
      factor b i * factor b j * half b * d.gramDerivative (back b x) i j := by
  simp only [OrbitData.gramDerivative,gram_change,deriv_const_mul_field]
  rw [deriv_back b (fun y => d.gram y i j)]
  ring

theorem endo_change (hb : 0 < b) (d : OrbitData) (x : ℝ) (i j : Fin 2) :
    ((resize b d).gramInverse x * (resize b d).gramDerivative x) i j =
      (factor b j / factor b i * half b) *
        (d.gramInverse (back b x) * d.gramDerivative (back b x)) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inv_change hb,dot_change]
  have hi := fac_ne hb i
  have hk := fac_ne hb k
  field_simp

theorem trace_change (hb : 0 < b) (d : OrbitData) (x : ℝ) :
    let A := (resize b d).gramInverse x * (resize b d).gramDerivative x
    let B := d.gramInverse (back b x) * d.gramDerivative (back b x)
    Matrix.trace (A * A) = half b ^ 2 * Matrix.trace (B * B) := by
  intro A B
  simp only [Matrix.trace,diag_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold A B
  rw [endo_change hb,endo_change hb]
  have hi := fac_ne hb i
  have hk := fac_ne hb k
  field_simp

theorem sandwich_change (hb : 0 < b) (d : OrbitData) (x : ℝ) (i j : Fin 2) :
    let A := resize b d
    (A.gramDerivative x * A.gramInverse x * A.gramDerivative x) i j =
      (factor b i * factor b j * half b ^ 2) *
        (d.gramDerivative (back b x) * d.gramInverse (back b x) *
          d.gramDerivative (back b x)) i j := by
  intro A
  rw [Matrix.mul_assoc,Matrix.mul_assoc (d.gramDerivative _),
    Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold A
  rw [dot_change,endo_change hb]
  have hk := fac_ne hb k
  field_simp

theorem hRadial_change (b : ℝ) (d : OrbitData) :
    (resize b d).hRadial = fun x => half b * d.hRadial (back b x) := by
  funext x
  unfold OrbitData.hRadial
  change -deriv (fun y => d.gamma (back b y)) x / d.gamma (back b x) = _
  rw [deriv_back]
  ring

theorem hAngular_change (b : ℝ) (d : OrbitData) (x : ℝ) (i : Fin 2) :
    (resize b d).hAngular x i = factor b i * d.hAngular (back b x) i := by
  unfold OrbitData.hAngular
  rw [gram_change,show factor b 0 = 1 from rfl,mul_one,mul_div_assoc]
  rfl

theorem det_deriv_change (hb : 0 < b) (d : OrbitData) :
    deriv (resize b d).determinant = fun x => (half b)⁻¹ * deriv d.determinant (back b x) := by
  funext x
  rw [det_change,deriv_const_mul_field,deriv_back]
  have hn := (half_pos hb).ne'
  field_simp

theorem det_two_change (hb : 0 < b) (d : OrbitData) (x : ℝ) :
    iteratedDeriv 2 (resize b d).determinant x = iteratedDeriv 2 d.determinant (back b x) := by
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [det_deriv_change hb,deriv_const_mul_field,deriv_back]
  have hn := (half_pos hb).ne'
  field_simp

theorem flux_change (hb : 0 < b) (d : OrbitData) (x : ℝ) (i j : Fin 2) :
    deriv (fun y => (resize b d).determinant y * (resize b d).gramDerivative y i j) x =
      factor b i * factor b j *
        deriv (fun y => d.determinant y * d.gramDerivative y i j) (back b x) := by
  have hn := (half_pos hb).ne'
  let f := fun y => d.determinant y * d.gramDerivative y i j
  have eq : (fun y => (resize b d).determinant y * (resize b d).gramDerivative y i j) =
      fun y => (factor b i * factor b j * (half b)⁻¹) * f (back b y) := by
    funext y
    unfold f
    rw [det_change,dot_change]
    field_simp
  rw [eq,deriv_const_mul_field,deriv_back]
  unfold f
  field_simp

theorem ricci_radial_change (hb : 0 < b) (d : OrbitData) (x : ℝ) :
    (resize b d).ricciRadial x = half b ^ 2 * d.ricciRadial (back b x) := by
  have hn := (half_pos hb).ne'
  simp only [OrbitData.ricciRadial]
  rw [trace_change hb,det_two_change hb,det_deriv_change hb,det_change]
  simp only [div_eq_mul_inv]
  field_simp

theorem ricci_angular_change (hb : 0 < b) (d : OrbitData) (x : ℝ) (i j : Fin 2) :
    (resize b d).ricciAngular x i j = factor b i * factor b j * d.ricciAngular (back b x) i j := by
  have hn := (half_pos hb).ne'
  unfold OrbitData.ricciAngular
  rw [flux_change hb,sandwich_change hb,det_change]
  field_simp

theorem vacuum (hb : 0 < b) (v : VacuumEquations Λ 0 b d) :
    VacuumEquations Λ (-1) 1 (resize b d) := by
  have hn := (half_pos hb).ne'
  constructor
  · intro x hx
    rw [ricci_radial_change hb,v.radial _ (back_open hb hx),hRadial_change,
      deriv_const_mul_field,deriv_back,det_deriv_change hb,det_change]
    simp only [div_eq_mul_inv]
    field_simp
  intro x hx i j
  rw [ricci_angular_change hb,v.angular _ (back_open hb hx),hAngular_change,
    hAngular_change,hRadial_change,dot_change,gram_change,det_change]
  field_simp

#print axioms trace_change
#print axioms sandwich_change
#print axioms ricci_radial_change
#print axioms ricci_angular_change
#print axioms vacuum
end PC3461.PositiveGlobal
end
