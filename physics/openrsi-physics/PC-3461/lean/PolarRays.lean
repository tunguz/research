import PolarCartesian

/- Evaluate the smooth disk tensor on both infinitesimal rotations.
No endpoint Taylor coefficients or divided-difference signs are
required from the chart. The vector u is computed from its basis. -/
open Set Filter Topology BiaxialHorizon Matrix
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Polar.Chart
variable {k : Raw} {s t : ℝ} (c : Chart k s)

def u : Vec := ![c.M 1 1/c.M.det,-c.M 1 0/c.M.det]
def entry (i j : Fin 2) (t : ℝ) :=
  (t*c.M 0 i)*(t*c.M 0 j)*c.A t+
    ((t*c.M 0 i)*c.M 1 j+(t*c.M 0 j)*c.M 1 i)*c.B t+c.M 1 i*c.M 1 j*c.C t
def angle (i : Fin 2) (t : ℝ) :=
  t*c.M 0 i*c.h (t,0) ey+c.M 1 i*c.h (t,0) ez

theorem primitive : c.M *ᵥ c.u = ![1,0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two,u] <;> field_simp [c.unit]
  · rw [Matrix.det_fin_two]; ring
  ring

theorem mem (ht : t ∈ Ico 0 c.R) : t ∈ ball c.R :=
  ⟨by linarith [ht.1,c.pos],ht.2⟩

theorem pair (ht : t ∈ Ico 0 c.R) (i j : Fin 2) :
    k.H.gram (k.ray s t) i j = c.entry i j t := by
  rw [c.angular _ ht]
  simp only [lift,spin,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,c.sym _ (c.inside (c.mem ht)) ez ey]
  unfold entry A B C
  ring

theorem form (ht : t ∈ Ico 0 c.R) (i : Fin 2) : k.beta (k.ray s t) i = c.angle i t := by
  rw [c.beta _ ht]
  simp [angle,lift,spin]
  ring

theorem even_entry (i j : Fin 2) : EvenRay c.R (c.entry i j) := by
  constructor
  · have a := c.ea.smooth
    have b := c.eb.smooth
    have d := c.ec.smooth
    unfold entry
    fun_prop
  intro t ht
  rw [entry,entry,c.ea.parity t ht,c.eb.parity t ht,c.ec.parity t ht]
  ring

theorem even_angle (i : Fin 2) : EvenRay c.R (c.angle i) := by
  constructor
  · have y := c.ch' ey
    have z := c.ch' ez
    unfold angle
    fun_prop
  intro t ht
  have h : c.h (-t,0) ey = -c.h (t,0) ey := by
    apply neg_eq_iff_eq_neg.mp
    simpa using c.turn_h ht ey
  have l : c.h (-t,0) ez = c.h (t,0) ez := by simpa using c.turn_h ht ez
  rw [angle,angle,h,l]
  ring

theorem even_metric (i j : Fin 2) :
    EvenRay c.R (k.reflect s (fun t => k.H.gram t i j)) := by
  apply (c.even_entry i j).congr
  intro t ht
  rw [Raw.reflect,c.pair ⟨abs_nonneg _,abs_lt.mpr ht⟩,(c.even_entry i j).at_abs ht]

theorem even_form (i : Fin 2) :
    EvenRay c.R (k.reflect s (fun t => k.beta t i)) := by
  apply (c.even_angle i).congr
  intro t ht
  rw [Raw.reflect,c.form ⟨abs_nonneg _,abs_lt.mpr ht⟩,(c.even_angle i).at_abs ht]

theorem determinant (ht : t ∈ Ico 0 c.R) :
    k.det (k.ray s t) = t^2*c.det t := by
  let x := k.ray s t
  change k.H.gram x 0 0*k.H.gram x 1 1 - k.H.gram x 0 1^2 = _
  unfold x
  rw [c.pair ht,c.pair ht,c.pair ht,det,Matrix.det_fin_two]
  unfold entry
  ring

theorem length (ht : t ∈ Ico 0 c.R) :
    k.H.axisNormSquared c.u (k.ray s t) = t^2*c.A t := by
  have e : k.H.axisNormSquared c.u (k.ray s t) =
      t^2*c.A t*(c.M *ᵥ c.u) 0^2+2*t*c.B t*(c.M *ᵥ c.u) 0*(c.M *ᵥ c.u) 1+
        c.C t*(c.M *ᵥ c.u) 1^2 := by
    simp only [OrbitData.axisNormSquared,dotProduct,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two,
      c.pair ht,entry]
    ring
  rw [e,c.primitive]
  simp

theorem collapse : (k.H.gram (k.ray s 0)).mulVec c.u = 0 := by
  ext i
  have e : (c.M *ᵥ c.u) 1 = 0 := by rw [c.primitive]; rfl
  simp [Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two,c.pair c.cent,entry]
  simp [Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two] at e
  linear_combination c.M 1 i*c.C 0*e

include c in
theorem trace : 0 < k.g11 (k.ray s 0)+k.g22 (k.ray s 0) := by
  change 0 < k.H.gram (k.ray s 0) 0 0+k.H.gram (k.ray s 0) 1 1
  have ne : 0 < c.M 1 0^2+c.M 1 1^2 := by
    have d := c.unit
    by_cases h : c.M 1 0 = 0
    · have p : c.M 1 1 ≠ 0 := by intro e; simp [Matrix.det_fin_two,h,e] at d
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero p)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  rw [c.pair c.cent,c.pair c.cent]
  unfold entry
  convert mul_pos ne (c.pc (zero_in c.pos)) using 1
  ring

def axis : k.Axis s :=
  ⟨c.u,c.R,c.sign,c.pos,c.small,c.even_metric 0 0,c.even_metric 0 1,
    c.even_metric 1 1,c.even_form,c.radialForm,c.form_odd,c.radial,c.det,c.ed,
    fun _ => c.pd,fun _ => c.determinant,c.A,c.ea,c.at_center,fun _ => c.length,c.trace,c.collapse⟩

#print axioms primitive
#print axioms even_metric
#print axioms even_form
#print axioms determinant
#print axioms length
#print axioms collapse
#print axioms trace
#print axioms axis
end PC3461.Polar.Chart
end
