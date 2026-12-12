import KerrPhysical
import KerrScalar

/- The physical warp, radial cubic, norm and signed twist in
centered volume coordinates. The only angle dependence is z and y,
the squares of the sine and cosine of the polar angle. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Kerr
open Global

def z (x : ℝ) := (1-x)/2
def y (x : ℝ) := (1+x)/2

namespace Horizon
variable (p : Horizon)

def m := p.w/2
def s := (p.v-p.u)/2
def L := p.u*p.v+p.ρ*p.w
def c := 4*p.L/(p.R*p.w)
def G := Kerr.G p.m p.s
def P := Kerr.P p.Λ p.c p.m p.s
def Q := Kerr.Q p.Λ p.c p.m p.s
def N (x : ℝ) := p.L*p.G x^2+(p.u*p.v)^2
def k := 16*p.a*p.b*(p.u*p.v)^2/(p.r^5*p.w)

theorem pm : 0 < p.m := half_pos p.pw
theorem pL : 0 < p.L := add_pos (mul_pos p.pu p.pv) (mul_pos p.pρ p.pw)
theorem pc : 0 < p.c := div_pos (mul_pos (by norm_num) p.pL) (mul_pos p.pR p.pw)
theorem margin : p.m^2-p.s^2=p.u*p.v := by unfold m s w; ring
theorem warp (x : ℝ) : p.G x = p.u*z x+p.v*y x := by unfold G Kerr.G z y m s w; ring
theorem mass_norm : 2*p.f*p.m = 1 := by rw [p.feq,m]; field_simp [p.pw.ne']
theorem curvature : p.c = 4*p.R*(1-p.l*(3*p.R+p.a^2+p.b^2))/(p.A*p.B) := by
  have e : 1-p.l*(3*p.R+p.a^2+p.b^2) = p.f-p.l*(p.A+p.B) := by unfold A B f; ring
  rw [e,p.feq,p.Aeq,p.Beq,c,L,l]
  field_simp [p.pR.ne',p.pu.ne',p.pv.ne',p.pw.ne']
  unfold w
  ring

theorem c₂ : p.c+2*p.Λ*p.m = 4*(p.u*p.v)/(p.R*p.w) := by
  unfold c Λ l m L
  field_simp [p.pR.ne',p.pw.ne']
  ring

theorem linear (x : ℝ) :
    p.c + 3*p.Λ*p.m + p.Λ*p.s*x = 4*(p.u*p.v-p.ρ*p.G x)/(p.R*p.w) := by
  unfold c Λ l L G Kerr.G m
  field_simp [p.pR.ne',p.pw.ne']
  ring

theorem range : Range p.Λ p.c p.m p.s := by
  refine ⟨p.ads,abs_lt.mpr ?_,?_,?_⟩
  · unfold m s w
    constructor <;> linarith [p.pu,p.pv]
  · have e : p.c+3*p.Λ*p.m-p.Λ*p.s = 4*p.u*p.h/(p.R*p.w) := by
      rw [← show p.c+3*p.Λ*p.m+p.Λ*p.s*(-1)=p.c+3*p.Λ*p.m-p.Λ*p.s by ring,p.linear,p.warp]
      unfold h z y
      ring
    rw [e]
    exact div_pos (mul_pos (mul_pos (by norm_num) p.pu) p.ph) (mul_pos p.pR p.pw)
  have e : p.c+3*p.Λ*p.m+p.Λ*p.s = 4*p.v*p.d/(p.R*p.w) := by
    rw [← mul_one (p.Λ*p.s),p.linear,p.warp]
    unfold d z y
    ring
  rw [e]
  exact div_pos (mul_pos (mul_pos (by norm_num) p.pv) p.pd) (mul_pos p.pR p.pw)

theorem pg {x : ℝ} (hx : x ∈ I) : 0 < p.G x := p.range.pg hx
theorem pp {x : ℝ} (hx : x ∈ I) : 0 < p.P x := p.range.pp hx
theorem pn (x : ℝ) : 0 < p.N x := add_pos_of_nonneg_of_pos
  (mul_nonneg p.pL.le (sq_nonneg _)) (pow_pos (mul_pos p.pu p.pv) _)

theorem radial (x : ℝ) : p.Q x = 4*(1-x^2)*(p.u*p.v-p.ρ*p.G x)/(p.R*p.w) := by
  rw [Q,Kerr.Q,p.linear]
  ring

theorem norm (x : ℝ) : p.P x = 4*p.N x/(p.R*p.w*p.G x) := by
  rw [P,Kerr.P,Kerr.N,p.margin,p.c₂]
  change (p.c*p.G x^2+_) / p.G x = _
  unfold c N
  ring

theorem signed : p.k^2 = K p.Λ p.c p.m p.s := by
  have e : (p.c+p.Λ*p.m)^2-p.Λ^2*p.s^2 =
      16*p.u*p.v*(1-p.u)*(1-p.v)/(p.R*p.w)^2 := by
    unfold c Λ l m s L
    field_simp [p.pR.ne',p.pw.ne']
    unfold ρ w
    ring
  rw [K,p.margin,p.c₂,e,k]
  simp only [div_pow,mul_pow,p.au,p.bv]
  unfold m R
  field_simp [p.pu.ne',p.pv.ne',p.pw.ne',p.pr.ne']
  ring

theorem system : Negative.System p.Λ p.c (p.k^2) (-1) 1 p.G p.P p.Q := by
  rw [p.signed]
  exact p.range.system

#print axioms warp
#print axioms curvature
#print axioms radial
#print axioms norm
#print axioms signed
#print axioms system
end Horizon
end PC3461.Kerr
end
