import HopfBase

/- Differentiation in the actual rod angles, measured in radians. -/
open Set Filter Topology
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Hopf
open Global AdSGeometry
variable {x : E} {a : Space} {d : ℝ}

def left (a : Space) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => 2*Real.pi*(phase a x).1
      map_add' := by intro x y; simp only [phase,map_add]; ring
      map_smul' := by intro t x; simp only [phase,map_smul,smul_eq_mul,RingHom.id_apply]; ring }

def right (a : Space) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => 2*Real.pi*(phase a x).2
      map_add' := by intro x y; simp only [phase,map_add]; ring
      map_smul' := by intro t x; simp only [phase,map_smul,smul_eq_mul,RingHom.id_apply]; ring }

def d₁ (x : E) := (1+ξ x)/2
def d₂ (x : E) := (1-ξ x)/2

def component (d t : ℝ) : ℂ :=
  (Real.sqrt d : ℂ) * Complex.exp ((t:ℂ)*Complex.I)

def speed (d t p u : ℝ) : ℂ :=
  ((↑(p/(2*Real.sqrt d)) : ℂ)+(Real.sqrt d : ℂ)*(u*Complex.I))*Complex.exp ((t:ℂ)*Complex.I)

theorem phase_z (a : Space) (hx : x ∈ band) :
    z a x = (component (d₁ x) (left a x),component (d₂ x) (-right a x)) := by
  unfold z
  rw [point_val (Ioo_subset_Icc_self hx)]
  change (_,conj ((↑(Real.sqrt (d₂ x)) : ℂ) * Complex.exp (↑(right a x)*Complex.I))) = _
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,← neg_mul,← Complex.ofReal_neg]
  rfl

theorem depths (hx : x ∈ band) : 0 < d₁ x ∧ 0 < d₂ x := by
  have hi : ξ x ∈ J := hx
  unfold d₁ d₂
  constructor <;> linarith [hi.1,hi.2]

theorem smooth (a : Space) (hx : x ∈ band) : ContDiffAt ℝ 2 (z a) x := by
  have h (d t : E → ℝ) (cd : ContDiffAt ℝ 2 d x) (ct : ContDiffAt ℝ 2 t x)
      (pos : 0 < d x) : ContDiffAt ℝ 2 (fun w => component (d w) (t w)) x := by
    change ContDiffAt ℝ 2 (fun w => Complex.ofRealCLM (Real.sqrt (d w)) *
      Complex.exp (Complex.ofRealCLM (t w)*Complex.I)) x
    fun_prop (disch := positivity)
  exact ((h d₁ (left a) (by unfold d₁; fun_prop) (by fun_prop) (depths hx).1).prodMk
    (h d₂ (fun w => -right a w) (by unfold d₂; fun_prop) (by fun_prop)
      (depths hx).2)).congr_of_eventuallyEq
    ((band_open.eventually_mem hx).mono (fun _ hz => phase_z a hz))

private theorem derivative {y t : ℝ → ℝ} {p u : ℝ}
    (dy : HasDerivAt y p 0) (dt : HasDerivAt t u 0) (pos : 0 < y 0) :
    HasDerivAt (fun z => component (y z) (t z)) (speed (y 0) (t 0) p u) 0 := by
  refine ((dy.sqrt pos.ne').ofReal_comp.fun_mul
    (dt.ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
  unfold speed
  ring

theorem differential (a : Space) (hx : x ∈ band) (w : E) :
    Dz a x w = (speed (d₁ x) (left a x) (ξ w/2) (left a w),
                speed (d₂ x) (-right a x) (-ξ w/2) (-right a w)) := by
  have dr := proj ξ (ray_d x w)
  have h1 := derivative ((dr.const_add 1).div_const 2) (proj (left a) (ray_d x w))
    (by rw [ray_zero]; exact (depths hx).1)
  have h2 := derivative ((dr.const_sub 1).div_const 2) (proj (right a) (ray_d x w)).fun_neg
    (by rw [ray_zero]; exact (depths hx).2)
  simp only [ray_zero] at h1 h2
  exact (along ((smooth a hx).differentiableAt (by norm_num)) w).unique
    ((h1.prodMk h2).congr_of_eventuallyEq
      ((ray_mem band_open hx w).mono (fun _ hy => phase_z a hy)))

theorem speed_norm (hd : 0 < d) (t p u : ℝ) :
    ‖speed d t p u‖^2 = p^2/(4*d)+d*u^2 := by
  rw [speed,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,Complex.add_im,Complex.mul_im,mul_zero,mul_one,
    zero_mul,sub_zero,zero_add,add_zero]
  rw [← sq,div_pow,mul_pow,Real.sq_sqrt hd.le,← sq,mul_pow,Real.sq_sqrt hd.le]
  ring

theorem speed_contact (hd : 0 < d) (t p u : ℝ) :
    conj (component d t)*speed d t p u = (↑(p/2) : ℂ) + ↑(d*u)*Complex.I := by
  let c := Complex.exp ((t:ℂ)*Complex.I)
  have e : conj c * c = 1 := by
    rw [Complex.conj_mul']
    simp [c,Complex.norm_exp_ofReal_mul_I]
  have eq : (Real.sqrt d : ℂ)^2 = d := by exact_mod_cast Real.sq_sqrt hd.le
  have nz : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  unfold component speed
  rw [map_mul,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  change _ * conj c * (_ * c) = _
  rw [mul_mul_mul_comm,e,mul_one]
  field_simp
  linear_combination (2*u*Complex.I)*eq

#print axioms smooth
#print axioms differential
#print axioms speed_norm
#print axioms speed_contact
end PC3461.Hopf
end
