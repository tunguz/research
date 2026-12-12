import KerrAngular

/- Five-dimensional Kerr--Schild form in the original time, radius
and azimuths. The radial argument t is the square of the ambient
radius. The polar coordinate is x = cos(2θ), with z = sin² θ.
KS is the full Lorentzian quadratic form on one tangent vector. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Kerr.Horizon
open Global
variable (p : Horizon) {x t : ℝ}

def A₀ (t : ℝ) := t+p.a^2
def B₀ (t : ℝ) := t+p.b^2
def f₀ (t : ℝ) := 1-p.l*t
def U₀ (x t : ℝ) := p.A₀ t*y x+p.B₀ t*z x
def F (x t : ℝ) := t/p.f₀ t*(z x/p.A₀ t+y x/p.B₀ t)
def Ω (t : ℝ) : Plane := ![p.a*p.f₀ t/p.A₀ t,p.b*p.f₀ t/p.B₀ t]
def χ (x t : ℝ) := t*p.U₀ x t/(p.A₀ t*p.B₀ t)
def E₀ (t : ℝ) := 1-p.l*(2*p.R+p.a^2+p.b^2+t)
def polar (x t : ℝ) := p.A₀ t/p.C*y x + p.B₀ t/p.D*z x +
    p.l*z x*y x*(p.A₀ t/p.C-p.B₀ t/p.D)^2/(p.W x*p.f₀ t)
def diag (x t : ℝ) (u v : Plane) :=
  p.A₀ t*z x/p.C*u 0*v 0 + p.B₀ t*y x/p.D*u 1*v 1
def KS (x t time dr dx : ℝ) (u : Plane) :=
  -p.f₀ t*p.W x*time^2 + p.F x t*dr^2 + p.polar x t/(4*(1-x^2))*dx^2 +
  p.diag x t u u + p.mass/p.U₀ x t*(p.W x*time+p.F x t*dr-p.one x u)^2

theorem pA₀ (ht : 0 < t) : 0 < p.A₀ t := add_pos_of_pos_of_nonneg ht (sq_nonneg _)
theorem pB₀ (ht : 0 < t) : 0 < p.B₀ t := add_pos_of_pos_of_nonneg ht (sq_nonneg _)
theorem pf₀ (ht : 0 < t) : 0 < p.f₀ t := by
  unfold f₀
  linarith [mul_neg_of_neg_of_pos p.neg ht]

theorem pU₀ (hx : x ∈ I) (ht : 0 < t) : 0 < p.U₀ x t := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h]
    simpa [U₀,z,y] using p.pB₀ ht
  exact add_pos_of_pos_of_nonneg (mul_pos (p.pA₀ ht) (by unfold y; linarith))
    (mul_nonneg (p.pB₀ ht).le (by unfold z; linarith [hx.2]))

theorem Delta (x : ℝ) : p.Δ x = p.C*y x+p.D*z x := by
  unfold Δ U f A B C D z y
  ring

theorem Weq (x : ℝ) : p.W x = p.Δ x/(p.C*p.D) := by
  rw [W,p.Delta]
  field_simp [p.pC.ne',p.pD.ne']
  ring

theorem polar_eq (hx : x ∈ I) (ht : 0 < t) : p.polar x t = p.U₀ x t/p.Δ x := by
  rw [polar,p.Weq,U₀]
  field_simp [p.pC.ne',p.pD.ne',(p.pΔ hx).ne',(p.pf₀ ht).ne']
  rw [p.Delta]
  unfold A₀ B₀ C D f₀ y z
  ring

theorem smear (ht : 0 < t) (x : ℝ) : p.W x-p.one x (p.Ω t) = p.χ x t := by
  simp only [W,one,Ω,Matrix.cons_val_zero,Matrix.cons_val_one,χ,U₀]
  field_simp [p.pC.ne',p.pD.ne',(p.pA₀ ht).ne',(p.pB₀ ht).ne']
  unfold A₀ B₀ C D f₀
  ring

theorem shift_pair (ht : 0 < t) (x : ℝ) (u : Plane) :
    p.diag x t (p.Ω t) u = p.f₀ t*p.one x u := by
  simp only [diag,one,Ω,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [(p.pA₀ ht).ne',(p.pB₀ ht).ne',p.pC.ne',p.pD.ne']

theorem gap_eq (hx : x ∈ I) (ht : 0 < t) :
    p.f₀ t - p.mass/p.U₀ x t*p.χ x t =
      (t-p.R)^2*p.E₀ t/(p.A₀ t*p.B₀ t) := by
  rw [χ]
  field_simp [(p.pA₀ ht).ne',(p.pB₀ ht).ne',(p.pU₀ hx ht).ne']
  exact p.factor t

theorem generator (hx : x ∈ I) (ht : 0 < t) (s dr dx : ℝ) (u : Plane) :
    p.KS x t s dr dx (u+s • p.Ω t) =
      p.F x t*dr^2+p.U₀ x t/p.Δ x/(4*(1-x^2))*dx^2+p.diag x t u u+
      p.mass/p.U₀ x t*(p.F x t*dr-p.one x u)^2+
      2*(p.mass/p.U₀ x t)*p.χ x t*p.F x t*s*dr-
      ((t-p.R)^2*p.E₀ t/(p.A₀ t*p.B₀ t))*(p.χ x t*s^2-2*s*p.one x u) := by
  have e : p.one x (u+s • p.Ω t) = p.one x u+s*p.one x (p.Ω t) := by
    simp [one]
    ring
  have d : p.diag x t (u+s • p.Ω t) (u+s • p.Ω t) =
      p.diag x t u u + 2*s*p.diag x t (p.Ω t) u + s^2*p.diag x t (p.Ω t) (p.Ω t) := by
    simp [diag]
    ring
  rw [KS,p.polar_eq hx ht,e,d,p.shift_pair ht,p.shift_pair ht,← p.gap_eq hx ht,← p.smear ht]
  ring

theorem χ_horizon (x : ℝ) : p.χ x p.R = p.G x := by
  change p.R*p.U x/(p.A*p.B) = _
  rw [p.Ueq,p.Aeq,p.Beq]
  field_simp [p.pu.ne',p.pv.ne',p.pR.ne']

theorem F_horizon (hx : x ∈ I) : p.mass/p.U x*p.F x p.R = 1 := by
  change p.mass/p.U x * (p.R/p.f*(z x/p.A+y x/p.B)) = _
  rw [mass]
  field_simp [p.pR.ne',p.pA.ne',p.pB.ne',p.pf.ne',(p.pU hx).ne']
  unfold U
  ring

#print axioms polar_eq
#print axioms generator
#print axioms χ_horizon
#print axioms F_horizon
end PC3461.Kerr.Horizon
end
