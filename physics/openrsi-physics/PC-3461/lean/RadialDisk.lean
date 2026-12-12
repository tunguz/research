import RadialSpin

/- Cartesian normal disk coordinates in the frame transverse to
the singular orbit. The third coordinate is the angular generator
of the integral complement, measured in radians. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Field.Spin
open LensTorus PC3461.Action Orbit Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

def base (b : Frame) (z : Base) : T := z.1 • b.f + z.2 • b.g
@[simp] theorem at_zero (b : Frame) : base b 0=0 := by simp [base]
@[simp] theorem at_real (b : Frame) (x : ℝ) : base b (x,0)=x • b.f := by simp [base]
theorem opposite (b : Frame) (z : Base) : base b (-z)= -base b z := by simp [base]; abel
theorem smooth_base (b : Frame) : ContDiff ℝ ∞ (base b) := by unfold base; fun_prop

def axis_field (a : Data H) (p : H) (b : Frame) (Q : Rod) (z : Base) :=
  V (a.coord p) (base b z) (per Q)

def push (a : Data H) (p : H) (b : Frame) (Q : Rod) (z : Base) : Tangent →ₗ[ℝ] T where
  toFun u := u.1 • b.f + u.2.1 • b.g + u.2.2 • axis_field a p b Q z
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [smul_smul]

def metric (a : Data H) (p : H) (b : Frame) (Q : Rod) (z : Base) :
    Tangent →ₗ[ℝ] Tangent →ₗ[ℝ] ℝ where
  toFun u := (a.g p (base b z) (push a p b Q z u)).toLinearMap.comp (push a p b Q z)
  map_add' := by intros; apply LinearMap.ext; intro; simp
  map_smul' := by intros; apply LinearMap.ext; intro; simp

def form (a : Data H) (p : H) (b : Frame) (Q : Rod) (z : Base) : Tangent →ₗ[ℝ] ℝ :=
  (a.h p (base b z)).toLinearMap.comp (push a p b Q z)

variable {a : Data H} {p : H} {b : Frame} {P Q : Rod} {z : Base}

theorem push_eq (u : Tangent) : push a p b Q z u =
    u.1 • b.f+u.2.1 • b.g+u.2.2 • axis_field a p b Q z := rfl
theorem metric_eq (u v : Tangent) : metric a p b Q z u v=
    a.g p (base b z) (push a p b Q z u) (push a p b Q z v) := rfl
theorem form_eq (u : Tangent) : form a p b Q z u=a.h p (base b z) (push a p b Q z u) := rfl
@[simp] theorem push_x : push a p b Q z ex=b.f := by simp [push_eq,ex]
@[simp] theorem push_y : push a p b Q z ey=b.g := by simp [push_eq,ey]
@[simp] theorem push_z : push a p b Q z ez=axis_field a p b Q z := by simp [push_eq,ez]

def Regular (a : Data H) (p : H) (b : Frame) (Q : Rod) (z : Base) :=
  base b z ∈ (a.coord p).source ∧ dot b.e (axis_field a p b Q z) ≠ 0

theorem push_nonzero (r : Regular a p b Q z) {u : Tangent} (h : u≠0) :
    push a p b Q z u≠0 := by
  intro e
  have v := congrArg (dot b.e) e
  rw [push_eq,dot_add,dot_add,dot_smul,dot_smul,dot_smul,b.ef,b.eg,
    show dot b.e 0=0 by simp [dot],mul_zero,mul_zero,add_zero,zero_add] at v
  have m := (mul_eq_zero.mp v).resolve_right r.2
  rw [push_eq,m,zero_smul,add_zero] at e
  have i := congrArg (dot b.f) e
  have j := congrArg (dot b.g) e
  simp [dot_add,dot_smul,b.ff,b.fg,show dot b.f 0=0 by simp [dot]] at i
  simp [dot_smul,b.gg,i,show dot b.g 0=0 by simp [dot]] at j
  exact h (Prod.ext i (Prod.ext j m))

theorem axis_smooth (h : base b z ∈ (a.coord p).source) (Q : Rod) :
    ContDiffAt ℝ ∞ (axis_field a p b Q) z :=
  (a.field_smooth p h (per Q)).comp z (smooth_base b).contDiffAt

theorem push_smooth (h : base b z ∈ (a.coord p).source) (Q : Rod) (u : Tangent) :
    ContDiffAt ℝ ∞ (fun x => push a p b Q x u) z :=
  contDiffAt_const.add ((contDiffAt_const (c:=u.2.2)).smul (axis_smooth h Q))

theorem metric_smooth (h : base b z ∈ (a.coord p).source) (Q : Rod) (u v : Tangent) :
    ContDiffAt ℝ ∞ (fun x => metric a p b Q x u v) z :=
  (((a.smooth_g p _ h).comp z (smooth_base b).contDiffAt).clm_apply
    (push_smooth h Q u)).clm_apply (push_smooth h Q v)

theorem form_smooth (h : base b z ∈ (a.coord p).source) (Q : Rod) (u : Tangent) :
    ContDiffAt ℝ ∞ (fun x => form a p b Q x u) z :=
  ((a.smooth_h p _ h).comp z (smooth_base b).contDiffAt).clm_apply (push_smooth h Q u)

theorem regular_near (d : Axis (a.action.chart p) b P Q) :
    ∀ᶠ z in 𝓝 (0:Base), Regular a p b Q z := by
  have e : base b 0 ∈ (a.coord p).source := by rw [at_zero]; exact (a.action.chart p).at_zero
  have u := (dot_cont b.e).continuousAt.comp (axis_smooth e Q).continuousAt
  have m : dot b.e (axis_field a p b Q 0) ≠ 0 := by
    obtain ⟨c,hc,k⟩ := d.tangent
    change velocity (a.coord p) (direction Q) = c • b.e at k
    rw [axis_field,at_zero,V_zero,per,map_smul,k,dot_smul,dot_smul,b.ee,mul_one]
    exact mul_ne_zero (inv_ne_zero (by positivity)) hc
  exact ((smooth_base b).continuous.continuousAt.eventually
    ((a.coord p).open_source.eventually_mem e)).and (u.eventually_ne m)

#print axioms push_nonzero
#print axioms metric_smooth
#print axioms form_smooth
#print axioms regular_near
end PC3461.Field.Spin
end
