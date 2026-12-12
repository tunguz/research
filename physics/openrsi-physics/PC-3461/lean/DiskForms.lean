import DiskRods

/- Write the metric, one-form, and warped spacetime square directly
in Cartesian velocities. The two removable divisions are made *before*
substitution into the Cartesian chart. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Disk
open Global

/-- Position is (u,v) and the third velocity is the uncollapsed angle.
The ignored coordinate of the base point is that angle itself. -/
abbrev Base := ℝ × ℝ
abbrev Vel := ℝ × ℝ × ℝ
def t (z : Base) := z.1^2+z.2^2
def r (z : Base) (v : Vel) := z.1*v.1+z.2*v.2.1
def j (z : Base) (v : Vel) := z.1*v.2.1-z.2*v.1
def norm2 (v : Vel) := v.1^2+v.2.1^2

def rem (f : ℝ → ℝ) := dslope f 0
theorem rem_zero (f : ℝ → ℝ) : rem f 0 = deriv f 0 := dslope_same f _
theorem rem_eq (f : ℝ → ℝ) (x : ℝ) : x * rem f x = f x-f 0 := by
  simpa only [sub_zero,smul_eq_mul,rem] using sub_smul_dslope f 0 x
theorem rem_an {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) : AnalyticAt ℝ (rem f) 0 := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

structure Form where
  G : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  W : ℝ → ℝ
  A : ℝ
  B : ℝ
  other : ℝ

namespace Form
variable (d : Form)
def radial (x : ℝ) := 4*d.G x/rem d.Q x
def angular (x : ℝ) := rem d.Q x/(d.G x*d.P x)
def defect (x : ℝ) := d.A^2 * d.angular x - d.radial x
def eta (z : Base) (v : Vel) :=
  d.A * rem d.W (t z) * j z v + d.B * (d.W (t z)-d.other) * v.2.2
def block (z : Base) (v : Vel) :=
  d.radial (t z)*norm2 v + rem d.defect (t z)*(j z v)^2 +
    d.angular (t z)*(2*d.A*d.B*j z v*v.2.2 + t z*d.B^2*v.2.2^2)
def metric (z : Base) (v : Vel) := d.block z v + d.P (t z)*(d.eta z v)^2
def one (z : Base) (v : Vel) :=
  (-2*deriv d.G (t z)*r z v + d.P (t z)*d.eta z v)/d.G (t z)
def spacetime (z : Base) (v : Vel) (R V S : ℝ) :=
  d.G (t z)*(-(R*V)^2+2*V*S) + d.block z v + d.P (t z)*(d.eta z v + R*V)^2

structure Good : Prop where
  ag : AnalyticAt ℝ d.G 0
  ap : AnalyticAt ℝ d.P 0
  aq : AnalyticAt ℝ d.Q 0
  aw : AnalyticAt ℝ d.W 0
  g : 0 < d.G 0
  p : 0 < d.P 0
  q : d.Q 0 = 0
  slope : 0 < rem d.Q 0
  cone : d.defect 0 = 0
  distinct : d.W 0 ≠ d.other
  a : 0 < d.A
  b : 0 < d.B

variable {d}
theorem Good.radial (h : Good d) : AnalyticAt ℝ d.radial 0 :=
  (analyticAt_const.fun_mul h.ag).fun_div (rem_an h.aq) h.slope.ne'
theorem Good.angular (h : Good d) : AnalyticAt ℝ d.angular 0 :=
  (rem_an h.aq).fun_div (h.ag.fun_mul h.ap) (mul_pos h.g h.p).ne'
theorem Good.defect (h : Good d) : AnalyticAt ℝ (rem d.defect) 0 :=
  rem_an ((analyticAt_const.fun_mul h.angular).fun_sub h.radial)

theorem center (d : Form) (v : Vel) :
    d.metric 0 v = (4*d.G 0/deriv d.Q 0)*norm2 v +
      d.P 0*(d.B*(d.W 0-d.other)*v.2.2)^2 ∧
    d.one 0 v = d.P 0*(d.B*(d.W 0-d.other)*v.2.2)/d.G 0 := by
  simp [metric,one,block,eta,Form.radial,rem_zero,norm2,j,t,r]

theorem Good.positive (h : Good d) (v : Vel) (hv : v ≠ 0) : 0 < d.metric 0 v := by
  rw [(d.center v).1]
  have hs : 0 < deriv d.Q 0 := by rw [← rem_zero]; exact h.slope
  have hr := div_pos (mul_pos (by norm_num : (0:ℝ)<4) h.g) hs
  by_cases ht : v.2.2 = 0
  · have hn : 0 < norm2 v := by
      unfold norm2
      by_contra! he
      have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.2.1]
      have h2 : v.2.1 = 0 := by nlinarith [sq_nonneg v.1]
      exact hv (Prod.ext h1 (Prod.ext h2 ht))
    exact add_pos_of_pos_of_nonneg (mul_pos hr hn) (mul_nonneg h.p.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le (by unfold norm2; positivity))
      (mul_pos h.p (sq_pos_of_ne_zero (mul_ne_zero
        (mul_ne_zero h.b.ne' (sub_ne_zero.mpr h.distinct)) ht)))

end Form
def make (a : Space) (s : ℝ) (G P Q W : ℝ → ℝ) : Form :=
  ⟨G,P,Q,W,scale a s,scale a (-s),a.ω s⟩

theorem good {a : Space} {s : ℝ} {G P Q W : ℝ → ℝ}
    (h : Twisted a) (hs : s^2 = 1) (e : Extension a s G P Q W) :
    (make a s G P Q W).Good := by
  have g : 0 < G 0 := (a.model.pg _ (endpoint hs)).trans_eq e.germ.g0.symm
  have p : 0 < P 0 := (a.model.pp _ (endpoint hs)).trans_eq e.germ.p0.symm
  have q : rem Q 0 = slope s a.Q := (rem_zero _).trans e.germ.slope
  refine ⟨e.germ.ag,e.germ.ap,e.germ.aq,e.aw,g,p,e.germ.q0,
    (start a.model hs).1.trans_eq q.symm,?_,?_,scale_pos _ hs,scale_pos _ (by rwa [neg_sq])⟩
  · simp only [Form.defect,Form.angular,Form.radial,make,e.germ.g0,e.germ.p0,q,
      scale_sq a hs,sub_self]
  · change W 0 ≠ a.ω s
    rw [e.w0]
    exact distinct h hs

#print axioms Form.Good.positive
#print axioms good
end PC3461.Disk
end
