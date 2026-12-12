import RadialRotate

/- Convert the ordered primitive rod and its integral complement to
the original angular generators. Both frames use radians. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Field.Spin
open LensTorus PC3461.Action Orbit Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {a : Data H} {p : H} {b : Frame} {P Q : Rod}

def basis (P Q : Rod) : Mat := !![(Q.2:ℝ),-(Q.1:ℝ); -(P.2:ℝ),(P.1:ℝ)]

theorem det_one (d : Axis (a.action.chart p) b P Q) : (basis P Q).det=1 := by
  have e := d.basis
  unfold Orbit.det at e
  have k : (P.1:ℝ)*Q.2-(P.2:ℝ)*Q.1=1 := by exact_mod_cast e
  simp [Matrix.det_fin_two,basis]
  linarith

theorem basis_eq (d : Axis (a.action.chart p) b P Q) (i : Fin 2) :
    (basis P Q 0 i) • per P+(basis P Q 1 i) • per Q = radians i := by
  have e := d.basis
  unfold Orbit.det at e
  have k : (P.1:ℝ)*Q.2-(P.2:ℝ)*Q.1=1 := by exact_mod_cast e
  fin_cases i <;> apply Prod.ext <;> simp [radians,basis,per,direction]
  · linear_combination (2*Real.pi)⁻¹*k
  · ring
  · ring
  linear_combination (2*Real.pi)⁻¹*k

theorem angular (d : Axis (a.action.chart p) b P Q) {x : ℝ}
    (hx : x • b.f ∈ (a.coord p).source) (i : Fin 2) :
    push a p b Q (x,0) (lift (basis P Q) i x) = generator (a.coord p) (x • b.f) i := by
  rw [lift,spin,map_add,map_smul,map_smul,map_smul,push_y,push_z,axis_field,at_real,
    generator,← basis_eq d i,map_add,map_smul,map_smul,primitive_rate d hx]

theorem link_metric (d : Axis (a.action.chart p) b P Q) {x : ℝ}
    (hx : x • b.f ∈ (a.coord p).source) (i j : Fin 2) :
    metric a p b Q (x,0) (lift (basis P Q) i x) (lift (basis P Q) j x) =
      a.G p (x • b.f) i j := by
  rw [metric_eq,at_real,angular d hx,angular d hx]
  rfl

theorem link_form (d : Axis (a.action.chart p) b P Q) {x : ℝ}
    (hx : x • b.f ∈ (a.coord p).source) (i : Fin 2) :
    form a p b Q (x,0) (lift (basis P Q) i x) = a.B p (x • b.f) i := by
  rw [form_eq,at_real,angular d hx]
  rfl

#print axioms det_one
#print axioms basis_eq
#print axioms angular
#print axioms link_metric
#print axioms link_form
end PC3461.Field.Spin
end
