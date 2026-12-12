import KerrProfile

/- Angular block in the original primitive azimuths and the rotation
vector obtained by differentiating the horizon angular velocities.
A constant second vector is chosen to normalize the volume form. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace PC3461.Kerr.Horizon
open Global

variable (p : Horizon) {x : ℝ}

def U (x : ℝ) := p.A*y x+p.B*z x
def Δ (x : ℝ) := p.f+p.l*p.U x
def W (x : ℝ) := z x/p.C+y x/p.D
def one (x : ℝ) (t : Plane) := p.a*z x/p.C*t 0 + p.b*y x/p.D*t 1
def H (x : ℝ) (t l : Plane) :=
  p.A*z x/p.C*t 0*l 0 + p.B*y x/p.D*t 1*l 1 + p.mass/p.U x*p.one x t*p.one x l

def e : Plane := ![2*p.r*p.a*p.C/p.A^2,2*p.r*p.b*p.D/p.B^2]
def second : Plane := ![0,2*p.h/(p.a*p.u*p.w)]
def Jdet := 4*p.r*p.C*p.D/(p.A*p.B)
def β (x : ℝ) (t : Plane) := p.a*z x*p.u/p.d*t 0 + p.b*y x*p.v/p.h*t 1
def ω (x : ℝ) := p.b*p.r*p.v^2*y x*(p.G x+p.u)/(p.a*p.u*p.N x)

theorem Ueq (x : ℝ) : p.U x = p.R*p.G x/(p.u*p.v) := by
  rw [U,p.Aeq,p.Beq,p.warp]
  field_simp [p.pu.ne',p.pv.ne']
  ring

theorem pU (hx : x ∈ I) : 0 < p.U x := by
  rw [p.Ueq]
  exact div_pos (mul_pos p.pR (p.pg hx)) (mul_pos p.pu p.pv)

theorem Δeq (x : ℝ) : p.Δ x = (p.u*p.v-p.ρ*p.G x)/(p.w*p.u*p.v) := by
  rw [Δ,p.feq,p.Ueq,l]
  field_simp [p.pR.ne',p.pu.ne',p.pv.ne',p.pw.ne']
  ring

theorem pΔ (hx : x ∈ I) : 0 < p.Δ x := by
  have e : p.Δ x = p.C*y x+p.D*z x := by unfold Δ U f C D A y z; unfold B; ring
  rw [e]
  rcases hx.1.eq_or_lt with h|h
  · rw [← h]
    simpa [y,z] using p.pD
  exact add_pos_of_pos_of_nonneg (mul_pos p.pC (by unfold y; linarith))
    (mul_nonneg p.pD.le (by unfold z; linarith [hx.2]))

theorem pJ : 0 < p.Jdet :=
  div_pos (mul_pos (mul_pos (mul_pos (by norm_num) p.pr) p.pC) p.pD) (mul_pos p.pA p.pB)

theorem e₁ : p.e 0 = 2*p.a*p.u*p.d/(p.r^3*p.w) := by
  change 2*p.r*p.a*p.C/p.A^2 = _
  rw [p.Aeq,p.Ceq,R]
  field_simp [p.pr.ne',p.pw.ne',p.pu.ne']

theorem e₂ : p.e 1 = 2*p.b*p.v*p.h/(p.r^3*p.w) := by
  change 2*p.r*p.b*p.D/p.B^2 = _
  rw [p.Beq,p.Deq,R]
  field_simp [p.pr.ne',p.pw.ne',p.pv.ne']

theorem jac : p.e 0 * p.second 1 = p.Jdet := by
  change p.e 0 * (2*p.h/(p.a*p.u*p.w)) = _
  rw [p.e₁,Jdet,p.Ceq,p.Deq,p.Aeq,p.Beq,R]
  field_simp [p.pr.ne',p.pw.ne',p.pv.ne',p.pu.ne',p.an]
  ring

theorem reduced (hx : x ∈ I) (t l : Plane) :
    p.H x t l = p.w*(p.R*z x/p.d*t 0*l 0+p.R*y x/p.h*t 1*l 1+
      p.β x t*p.β x l/p.G x) := by
  have e (t : Plane) : p.one x t = p.w*p.β x t := by
    rw [one,β,p.Ceq,p.Deq]
    field_simp [p.pd.ne',p.ph.ne',p.pw.ne',p.pu.ne',p.pv.ne']
  rw [H,p.Aeq,p.Beq,p.Ceq,p.Deq,e,e,p.mass_eq,p.Ueq]
  field_simp [p.pd.ne',p.ph.ne',p.pw.ne',p.pu.ne',p.pv.ne',p.pR.ne',(p.pg hx).ne']

theorem beta_e (x : ℝ) : p.β x p.e = 2*(p.ρ*p.G x+p.u*p.v)/(p.r*p.w) := by
  rw [β,p.e₁,p.e₂]
  field_simp [p.pd.ne',p.ph.ne',p.pw.ne',p.pr.ne']
  rw [p.au,p.bv]
  field_simp [p.pu.ne',p.pv.ne']
  rw [p.warp]
  unfold ρ w y z R
  ring

theorem He (hx : x ∈ I) (t : Plane) :
    p.H x p.e t =
      2*p.a*p.u^2*z x*(p.G x+p.v)/(p.r*p.d*p.G x)*t 0+
      2*p.b*p.v^2*y x*(p.G x+p.u)/(p.r*p.h*p.G x)*t 1 := by
  rw [p.reduced hx,p.beta_e,p.e₁,p.e₂,β,R]
  field_simp [p.pd.ne',p.ph.ne',p.pw.ne',p.pr.ne',(p.pg hx).ne']
  unfold d h
  ring

theorem Hee (hx : x ∈ I) : p.H x p.e p.e = p.P x := by
  rw [p.He hx,p.e₁,p.e₂,p.norm]
  field_simp [p.pd.ne',p.ph.ne',p.pw.ne',p.pr.ne',p.pR.ne',(p.pg hx).ne']
  rw [p.au,p.bv]
  field_simp [p.pu.ne',p.pv.ne']
  unfold N L
  rw [p.warp]
  unfold ρ w y z R
  ring

theorem Hes (hx : x ∈ I) : p.H x p.e p.second = p.P x*p.ω x := by
  rw [p.He hx,p.norm,ω]
  simp only [second,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,zero_add]
  unfold R
  field_simp [p.pr.ne',p.ph.ne',p.pu.ne',p.an,(p.pg hx).ne',p.pw.ne',(p.pn x).ne']
  ring

#print axioms jac
#print axioms reduced
#print axioms He
#print axioms Hee
#print axioms Hes
end PC3461.Kerr.Horizon
end
