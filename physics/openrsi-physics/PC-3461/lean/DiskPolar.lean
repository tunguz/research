import DiskAnalytic

/- Check pullback from actual regular-axis coordinates. The velocity
in the periodic plane is expressed in the two normalized rod vectors. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Disk
open Global

def angle (z : Base) (v : Vel) := j z v / t z
def axisVel (a : Space) (s : ℝ) (z : Base) (v : Vel) :=
  angle z v • rod a s + v.2.2 • rod a (-s)

def dx (s : ℝ) (z : Base) (v : Vel) := 2*r z v*s

def shear (a : Space) (x : ℝ) (u : Plane) := u 0 + a.ω x*u 1
def rest (a : Space) (x y : ℝ) (u : Plane) :=
  a.G x/a.Q x*y^2 + a.Q x/(a.G x*a.P x)*(u 1)^2
def regular (a : Space) (x y : ℝ) (u : Plane) :=
  rest a x y u + a.P x * shear a x u ^2
def normal (a : Space) (x y : ℝ) (u : Plane) :=
  (-deriv a.G x*y + a.P x*shear a x u)/a.G x
def warped (a : Space) (x y : ℝ) (u : Plane) (R V S : ℝ) :=
  a.G x * (-(R*V)^2+2*V*S) + rest a x y u + a.P x * (shear a x u + R*V)^2

theorem gram (a : Space) (x y : ℝ) (u : Plane) :
    regular a x y u = a.G x/a.Q x*y^2 + LensAxes.pair a.data x u u := by
  simp [regular,rest,shear,LensAxes.pair,Space.data,horizonData,
    OrbitData.gram,Matrix.mulVec_apply_eq_sum,dotProduct,Fin.sum_univ_two,div_eq_mul_inv]
  ring

theorem rotation (z : Base) (v : Vel) :
    t z * norm2 v = (r z v)^2+(j z v)^2 := by
  unfold t r j norm2
  ring

variable {s : ℝ} {d : Form} {z : Base}

private theorem combine {t r j n A B c D L E : ℝ} (ht : 0 < t)
    (e : t*n = r^2+j^2) (q : t*D=A^2*L-E) :
    E*n + D*j^2+L*(2*A*B*j*c+t*B^2*c^2) =
      E/t*r^2+t*L*(j/t*A+c*B)^2 := by
  rw [show D = (A^2*L-E)/t by rw [eq_div_iff ht.ne',mul_comm,q],
    show n = (r^2+j^2)/t by rw [eq_div_iff ht.ne',mul_comm,e]]
  field_simp
  ring

theorem block_polar (h : d.Good) (hs : s^2 = 1) (hz : 0 < t z) (v : Vel) :
    d.block z v = d.G (t z)/d.Q (t z)*(dx s z v)^2 +
      d.Q (t z)/(d.G (t z)*d.P (t z))*(angle z v*d.A+v.2.2*d.B)^2 := by
  have q := rem_eq d.Q (t z)
  rw [h.q,sub_zero] at q
  have l : t z * d.angular (t z) = d.Q (t z)/(d.G (t z)*d.P (t z)) := by
    rw [Form.angular,← mul_div_assoc,q]
  have e : d.radial (t z)/t z * (r z v)^2 = d.G (t z)/d.Q (t z)*(dx s z v)^2 := by
    rw [Form.radial,div_div,← q,dx,mul_pow,hs]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have u := rem_eq d.defect (t z)
  rw [h.cone,sub_zero] at u
  change t z * rem d.defect (t z) = d.A^2*d.angular (t z) - d.radial (t z) at u
  unfold Form.block angle
  rw [combine hz (rotation z v) u,e,l]

theorem eta_polar (d : Form) (hz : 0 < t z) (v : Vel) :
    d.eta z v = angle z v * d.A * (d.W (t z)-d.W 0) +
      v.2.2 * d.B * (d.W (t z)-d.other) := by
  rw [← rem_eq d.W (t z), Form.eta, angle]
  field_simp

structure Pulled (a : Space) (s : ℝ) (d : Form) (z : Base) : Prop where
  eq : ∀ v, d.metric z v = regular a (point s (t z)) (dx s z v) (axisVel a s z v)
  one : ∀ v, d.one z v = normal a (point s (t z)) (dx s z v) (axisVel a s z v)
  all : ∀ v R V S, d.spacetime z v R V S =
    warped a (point s (t z)) (dx s z v) (axisVel a s z v) R V S

theorem match_point {a : Space} {G P Q W : ℝ → ℝ} (h : Twisted a) (hs : s^2 = 1)
    (e : Extension a s G P Q W) (hz : 0 < t z) (g : G (t z) = a.G (point s (t z)))
    (p : P (t z) = a.P (point s (t z))) (q : Q (t z) = a.Q (point s (t z)))
    (w : W (t z) = a.ω (point s (t z))) (dg : deriv G (t z) = deriv a.G (point s (t z))*s) :
    Pulled a s (make a s G P Q W) z := by
  let d := make a s G P Q W
  have hd : d.Good := good h hs e
  have hb (v) : d.block z v = rest a (point s (t z)) (dx s z v) (axisVel a s z v) := by
    rw [block_polar hd hs hz v]
    simp only [d,make,rest,g,p,q,axisVel,rod,axisVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  have he (v) : d.eta z v = shear a (point s (t z)) (axisVel a s z v) := by
    rw [eta_polar d hz v]
    simp [d,make,shear,w,e.w0,axisVel,rod,axisVector]
    ring
  change Pulled a s d z
  have hg : d.G (t z) = _ := g
  have hp : d.P (t z) = _ := p
  have dh : deriv d.G (t z) = _ := dg
  refine ⟨fun v => ?_,fun v => ?_,fun v R V S => ?_⟩
  · rw [Form.metric,regular,hb,hp,he]
  · rw [Form.one,normal,hp,he,dh,hg,dx]
    ring
  · rw [Form.spacetime,warped,hb,hg,hp,he]

#print axioms gram
#print axioms block_polar
#print axioms match_point
end PC3461.Disk
end
