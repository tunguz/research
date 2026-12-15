import EvansVerified

/-! Recover the physical jet (Q, y dQ/dy) from the ten exact solutions.
The lapse factors are differentiated here, including at the matching
radius where one-sided derivatives are used. -/
open Set Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans

def radialInterval : Side → Set ℝ
  | .inner => Ioc 0 1
  | .outer => Ici 1

def radialInterior : Side → Set ℝ
  | .inner => Ioo 0 1
  | .outer => Ioi 1

theorem radial_mem {b : Side} {y : ℝ} (h : y ∈ radialInterior b) :
    y ∈ radialInterval b ∧ radialInterval b ∈ 𝓝 y := by
  cases b with
  | inner => exact ⟨Ioo_subset_Ioc_self h, Ioc_mem_nhds h.1 h.2⟩
  | outer => exact ⟨(show 1 < y from h).le,Ici_mem_nhds h⟩

theorem radial_positive {b : Side} {y : ℝ} (h : y ∈ radialInterval b) : 0 < y := by
  cases b with
  | inner => exact h.1
  | outer => exact zero_lt_one.trans_le h

theorem radial_maps (b : Side) : MapsTo (Symbol.arg b) (radialInterval b) (Ioc 0 1) := by
  intro y hy
  cases b with
  | inner => exact hy
  | outer => exact ⟨inv_pos.mpr (radial_positive hy), inv_le_one_of_one_le₀ hy⟩

theorem radial_arg_deriv (b : Side) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Symbol.arg b) (Symbol.orientation b * Symbol.arg b y / y) y := by
  cases b with
  | inner =>
    simp only [Symbol.arg,Symbol.orientation,one_mul,id_eq,div_self hy.ne']
    exact hasDerivAt_id y
  | outer =>
    refine ((hasDerivAt_id' y).inv hy.ne').congr_deriv ?_
    simp only [Symbol.arg,Symbol.orientation]
    ring

/-- The horizon factor is normalized to one at y=1. The infinity
factor is z² in the reciprocal radius z. -/
def radialEnvelope : Side → Rate → ℝ → ℝ
  | .inner, s, y => Real.exp (k s - k s * y⁻¹) * y^(685/2184 * k s)
  | .outer, _, y => (y⁻¹)^2

theorem radialEnvelope_one (b : Side) (s : Rate) : radialEnvelope b s 1 = 1 := by
  cases b <;> simp [radialEnvelope]

theorem radialEnvelope_inner (s : Rate) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (radialEnvelope .inner s)
      (radialEnvelope .inner s y * (k s * y⁻¹ + 685/2184 * k s) / y) y := by
  have h := hasDerivAt_id' y
  have hd := ((h.inv hy.ne').const_mul (k s)).const_sub (k s)
  have hp := h.rpow_const (p := 685/2184 * k s) (Or.inl hy.ne')
  refine (hd.exp.mul hp).congr_deriv ?_
  simp only [radialEnvelope,Pi.inv_apply,Real.rpow_sub_one hy.ne']
  ring

theorem radialEnvelope_outer (s : Rate) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (radialEnvelope .outer s) (radialEnvelope .outer s y * (-2) / y) y := by
  refine (((hasDerivAt_id' y).inv hy.ne').pow 2).congr_deriv ?_
  norm_num [radialEnvelope]
  ring

theorem radialFactor_deriv (b : Side) (s : Rate) {y : ℝ} (hy : 0 < y) (i : Fin 20) :
    HasDerivAt (fun t => radialEnvelope b s t * Symbol.diagonal b s t i)
      (radialEnvelope b s y * Symbol.logarithmic b s y i / y) y := by
  cases b with
  | inner =>
    have h := radialEnvelope_inner s hy
    induction i using Fin.addCases (m := 10) (n := 10) with
    | left i =>
      simp only [Symbol.logarithmic,Symbol.diagonal,Fin.append_left]
      refine (h.mul_const ((Pack.weights .inner i:ℝ)/4)).congr_deriv ?_
      ring
    | right i =>
      simp only [Symbol.logarithmic,Symbol.diagonal,Fin.append_right]
      have hd := ((((hasDerivAt_id' y).inv hy.ne').const_mul (k s)).const_add 1).const_mul
        ((Pack.weights .inner i:ℝ)/4)
      refine (h.mul hd).congr_deriv ?_
      simp only [Pi.inv_apply]
      ring
  | outer =>
    have h := radialEnvelope_outer s hy
    induction i using Fin.addCases (m := 10) (n := 10) with
    | left i =>
      simp only [Symbol.logarithmic,Symbol.diagonal,Fin.append_left]
      refine (h.mul_const ((Pack.weights .outer i:ℝ)/4)).congr_deriv ?_
      ring
    | right i =>
      simp only [Symbol.logarithmic,Symbol.diagonal,Fin.append_right]
      refine (h.mul_const ((Pack.weights .outer i:ℝ)/4)).congr_deriv ?_
      ring

theorem radial_diagonal_one (b : Side) (s : Rate) (i : Fin 20) :
    Symbol.diagonal b s 1 i = Pack.scale b s i := by
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i => rw [Symbol.diagonal,Fin.append_left,Pack.scale_top]
  | right i =>
    rw [Symbol.diagonal,Fin.append_right]
    cases b with
    | inner => rw [Pack.scale_inner]; simp
    | outer => rw [Pack.scale_outer]

#print axioms radialFactor_deriv
#print axioms radial_diagonal_one

theorem radialOperator (b : Side) (s : Rate) {y : ℝ} (hy : y ∈ radialInterval b)
    (v : Jet) (i : Fin 20) :
    Symbol.logarithmic b s y i * v i +
      Symbol.diagonal b s y i * (Symbol.orientation b * Symbol.arg b y) *
        Pack.motion b (Symbol.arg b y) s v i =
      ∑ j, Symbol.coeff y (w s) i j * Symbol.diagonal b s y j * v j := by
  let T := Pack.system b s
  let x := Symbol.arg b y
  let g := Pack.value T.g x
  let L := Symbol.logarithmic b s y i
  let D := Symbol.diagonal b s y i * (Symbol.orientation b * x)
  let c := fun j => Symbol.coeff y (w s) i j * Symbol.diagonal b s y j
  let a := fun j => Pack.value (T.a i j) x
  have hx := radial_maps b hy
  have hg : 0 < g := T.pos _ hx
  have hm : g * Pack.motion b x s v i = ∑ j, a j * v j :=
    (Pack.motion_iff b s hx v _).mp rfl i
  have eqn (j : Fin 20) :
      (if i = j then L*v j else 0) * g + D*(a j * v j) = c j * v j * g := by
    have h : (if i = j then L else 0)*g + D*a j = c j*g :=
      coefficient_identity b s (radial_positive hy) i j
    rw [show (if i = j then L*v j else 0) = (if i = j then L else 0)*v j by rw [ite_mul,zero_mul]]
    calc
      _ = ((if i = j then L else 0)*g + D*a j)*v j := by ring
      _ = _ := by rw [h]; ring
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => eqn j)
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_ite_eq,Finset.mem_univ,ite_true] at he
  change L * v i + D * Pack.motion b x s v i = ∑ j, c j * v j
  apply mul_right_cancel₀ hg.ne'
  rw [add_mul,mul_assoc D,mul_comm (Pack.motion b x s v i) g,hm]
  exact he

def physicalJet (b : Side) (s : Rate) (j : Fin 5) (y : ℝ) : Jet :=
  fun i => radialEnvelope b s y * Symbol.diagonal b s y i *
    ((Pack.family b).col s j).y (Symbol.arg b y) i

theorem physicalJet_one (b : Side) (s : Rate) (j : Fin 5) (i : Fin 20) :
    physicalJet b s j 1 i = (Pack.family b).output s i j := by
  have he : Symbol.arg b 1 = 1 := by cases b <;> simp [Symbol.arg]
  rw [Pack.Family.output_eq,physicalJet,radialEnvelope_one,one_mul,radial_diagonal_one,he]
  rfl

theorem physicalJet_within (b : Side) (s : Rate) (j : Fin 5) {y : ℝ} (hy : y ∈ radialInterval b)
    (i : Fin 20) : HasDerivWithinAt (fun t => physicalJet b s j t i)
      ((∑ l, Symbol.coeff y (w s) i l * physicalJet b s j y l) / y) (radialInterval b) y := by
  have hp := radial_positive hy
  let v := ((Pack.family b).col s j).y (Symbol.arg b y)
  have h := hasDerivWithinAt_pi.mp ((Pack.family b).equation s j _ (radial_maps b hy)) i
  have ha := h.comp y (radial_arg_deriv b hp).hasDerivWithinAt (radial_maps b)
  have hr := radialFactor_deriv b s hp i
  refine (hr.hasDerivWithinAt.mul ha).congr_deriv ?_
  calc
    _ = radialEnvelope b s y * (Symbol.logarithmic b s y i * v i +
        Symbol.diagonal b s y i * (Symbol.orientation b * Symbol.arg b y) *
          Pack.motion b (Symbol.arg b y) s v i) / y := by
      dsimp only [Function.comp_apply,v]
      ring
    _ = _ := by
      rw [radialOperator b s hy, mul_sum]
      congr 1
      exact sum_congr rfl fun l _ => by unfold physicalJet; dsimp only [v]; ring

theorem physicalJet_deriv (b : Side) (s : Rate) (j : Fin 5) {y : ℝ} (hy : y ∈ radialInterior b)
    (i : Fin 20) : HasDerivAt (fun t => physicalJet b s j t i)
      ((∑ l, Symbol.coeff y (w s) i l * physicalJet b s j y l) / y) y :=
  (physicalJet_within b s j (radial_mem hy).1 i).hasDerivAt (radial_mem hy).2

#print axioms radialOperator
#print axioms physicalJet_one
#print axioms physicalJet_deriv

/-- Physical response for an arbitrary linear combination of the five
canonical solutions at one end. -/
def physicalSum (b : Side) (s : Rate) (a : Amplitude) (y : ℝ) : Jet :=
  fun i => ∑ j, physicalJet b s j y i * a j

theorem physicalSum_one (b : Side) (s : Rate) (a : Amplitude) :
    physicalSum b s a 1 = ((Pack.family b).output s).mulVec a := by
  funext i
  simp only [physicalSum, physicalJet_one, Matrix.mulVec, dotProduct]

theorem physicalSum_within (b : Side) (s : Rate) (a : Amplitude) {y : ℝ}
    (hy : y ∈ radialInterval b) (i : Fin 20) :
    HasDerivWithinAt (fun t => physicalSum b s a t i)
      ((∑ l, Symbol.coeff y (w s) i l * physicalSum b s a y l) / y) (radialInterval b) y := by
  have hd (j : Fin 5) (_ : j ∈ Finset.univ) := (physicalJet_within b s j hy i).mul_const (a j)
  refine (HasDerivWithinAt.fun_sum hd).congr_deriv ?_
  simp only [physicalSum, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem physicalSum_deriv (b : Side) (s : Rate) (a : Amplitude) {y : ℝ}
    (hy : y ∈ radialInterior b) (i : Fin 20) :
    HasDerivAt (fun t => physicalSum b s a t i)
      ((∑ l, Symbol.coeff y (w s) i l * physicalSum b s a y l) / y) y :=
  (physicalSum_within b s a (radial_mem hy).1 i).hasDerivAt (radial_mem hy).2

#print axioms physicalSum_one
#print axioms physicalSum_within
#print axioms physicalSum_deriv
end PC3461.Evans
