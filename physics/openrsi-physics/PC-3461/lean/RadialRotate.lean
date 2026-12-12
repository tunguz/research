import RadialDisk

/- The half-turn throughout the normal disk and the quarter-turn
at the center are restrictions of actual ambient symmetries. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Field.Spin
open LensTorus PC3461.Action Orbit Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] [ContinuousVAdd Torus H]
  {a : Data H} {p : H} {b : Frame} {P Q : Rod} {z w : Base}
  (d : Axis (a.action.chart p) b P Q)
include d

theorem transform (s : UnitAddCircle)
    (hz : base b z ∈ (a.coord p).source) (hw : base b w ∈ (a.coord p).source)
    (e : R (a.coord p) (circle P s) (base b z) = base b w) (L : Tangent → Tangent)
    (m : ∀ u : Tangent, (L u).1 • b.f+(L u).2.1 • b.g=
      R (a.coord p) (circle P s) (u.1 • b.f + u.2.1 • b.g))
    (l : ∀ u, (L u).2.2=u.2.2) :
    (∀ u v, metric a p b Q w (L u) (L v)=metric a p b Q z u v) ∧
      (∀ u, form a p b Q w (L u)=form a p b Q z u) := by
  have j : Rel a p p (base b z) (base b w) (circle P s) :=
    ⟨hz,hw,((a.action.chart p).radial _ (fixed d s) _ hz).trans (congrArg _ e)⟩
  have f (u : Tangent) :
      push a p b Q w (L u) = D a p p (circle P s) (base b z) (push a p b Q z u) := by
    rw [push_eq,push_eq,map_add,map_smul,axis_field,axis_field,j.natural,m,l,
      normal_D j (fixed d s) e]
  exact ⟨fun u v => by rw [metric_eq,metric_eq,f,f,j.metric],
    fun u => by rw [form_eq,form_eq,f,j.covector]⟩

theorem half_turn (hz : base b z ∈ (a.coord p).source)
    (hw : base b (-z) ∈ (a.coord p).source) :
    (∀ u v, metric a p b Q (-z) (Polar.turn u) (Polar.turn v) = metric a p b Q z u v) ∧
      (∀ u, form a p b Q (-z) (Polar.turn u)=form a p b Q z u) := by
  let s := angle (-1) (by simp)
  have u : (s.toCircle:ℂ) = -1 := angle_to _ _
  have f : R (a.coord p) (circle P s) b.f= -b.f := by
    rw [real_axis d s,u]
    simp [b.normal]
  have g : R (a.coord p) (circle P s) b.g= -b.g := by
    rw [imag_axis d s,u]
    simp [b.normal]
  refine transform d s hz hw ?_ Polar.turn ?_ (fun _ => rfl)
  · simp [base,f,g]
  intro v
  simp [Polar.turn,f,g]

theorem quarter_turn (u v : Tangent) :
    metric a p b Q 0 (quarter u) (quarter v)=metric a p b Q 0 u v := by
  let s := angle Complex.I (by simp)
  have r : (s.toCircle:ℂ) = Complex.I := angle_to _ _
  have f : R (a.coord p) (circle P s) b.f=b.g := by
    rw [real_axis d s,r]
    simp [b.normal]
  have g : R (a.coord p) (circle P s) b.g= -b.f := by
    rw [imag_axis d s,r,Complex.I_mul_I]
    simp [b.normal]
  have e : base b 0 ∈ (a.coord p).source := by rw [at_zero]; exact (a.action.chart p).at_zero
  refine (transform d s e e (by simp) quarter ?_ (fun _ => rfl)).1 u v
  intro y
  simp [quarter,f,g,add_comm]

#print axioms transform
#print axioms half_turn
#print axioms quarter_turn
end PC3461.Field.Spin
end
