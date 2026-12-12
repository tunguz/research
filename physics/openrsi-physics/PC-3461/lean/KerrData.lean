import OrbitResolution

/- Physical Kerr--AdS parameters. The Kerr--Schild coefficient λ
is one fourth of the Einstein constant and mass denotes twice the
black-hole mass. Spins are signed and may be equal. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Kerr
open Global

def polynomial (l a b mass y : ℝ) :=
  (1-l*y)*(y+a^2)*(y+b^2)-mass*y

structure Physical (l r a b mass : ℝ) : Prop where
  ads : l < 0
  radius : 0 < r
  xi₁ : 0 < 1+l*a^2
  xi₂ : 0 < 1+l*b^2
  root : polynomial l a b mass (r^2) = 0
  double : HasDerivAt (polynomial l a b mass) 0 (r^2)

structure Horizon where
  r : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  pr : 0 < r
  pu : 0 < u
  pv : 0 < v
  gap : u+v < 1
  left : 1-(u+v) < u
  right : 1-(u+v) < v
  sa : a^2*u = r^2*(1-u)
  sb : b^2*v = r^2*(1-v)

namespace Horizon
variable (p : Horizon)
def w := p.u+p.v
def ρ := 1-p.w
def R := p.r^2
def d := p.u-p.ρ
def h := p.v-p.ρ
def A := p.R+p.a^2
def B := p.R+p.b^2
def l := -p.ρ/(p.R*p.w)
def Λ := 4*p.l
def f := 1-p.l*p.R
def C := 1+p.l*p.a^2
def D := 1+p.l*p.b^2
def mass := p.f*p.A*p.B/p.R

theorem pw : 0 < p.w := add_pos p.pu p.pv
theorem pρ : 0 < p.ρ := sub_pos.mpr p.gap
theorem pd : 0 < p.d := sub_pos.mpr p.left
theorem ph : 0 < p.h := sub_pos.mpr p.right
theorem pR : 0 < p.R := pow_pos p.pr _
theorem pA : 0 < p.A := add_pos_of_pos_of_nonneg p.pR (sq_nonneg _)
theorem pB : 0 < p.B := add_pos_of_pos_of_nonneg p.pR (sq_nonneg _)
theorem neg : p.l < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos p.pρ) (mul_pos p.pR p.pw)
theorem ads : p.Λ < 0 := mul_neg_of_pos_of_neg (by norm_num) p.neg

theorem Aeq : p.A = p.R/p.u := by
  rw [eq_div_iff p.pu.ne',A,R,add_mul,p.sa]
  ring
theorem Beq : p.B = p.R/p.v := by
  rw [eq_div_iff p.pv.ne',B,R,add_mul,p.sb]
  ring
theorem feq : p.f = 1/p.w := by
  unfold f l ρ
  field_simp [p.pR.ne',p.pw.ne']
  ring
theorem Ceq : p.C = p.d/(p.w*p.u) := by
  rw [show p.C = p.f+p.l*p.A by unfold C f A; ring,p.feq,p.Aeq,l,d]
  field_simp [p.pR.ne',p.pw.ne',p.pu.ne']; ring
theorem Deq : p.D = p.h/(p.w*p.v) := by
  rw [show p.D = p.f+p.l*p.B by unfold D f B; ring,p.feq,p.Beq,l,h]
  field_simp [p.pR.ne',p.pw.ne',p.pv.ne']; ring
theorem mass_eq : p.mass = p.R/(p.w*p.u*p.v) := by
  rw [mass,p.feq,p.Aeq,p.Beq]
  field_simp [p.pR.ne',p.pw.ne',p.pu.ne',p.pv.ne']
theorem pf : 0 < p.f := by rw [p.feq]; exact one_div_pos.mpr p.pw
theorem pC : 0 < p.C := by rw [p.Ceq]; exact div_pos p.pd (mul_pos p.pw p.pu)
theorem pD : 0 < p.D := by rw [p.Deq]; exact div_pos p.ph (mul_pos p.pw p.pv)
theorem pmass : 0 < p.mass := div_pos (mul_pos (mul_pos p.pf p.pA) p.pB) p.pR
theorem au : p.a^2 = p.R*(1-p.u)/p.u := (eq_div_iff p.pu.ne').mpr p.sa
theorem bv : p.b^2 = p.R*(1-p.v)/p.v := (eq_div_iff p.pv.ne').mpr p.sb
theorem an : p.a ≠ 0 := by
  have e := p.au
  have l : 0 < 1-p.u := by linarith [p.gap,p.pv]
  exact sq_pos_iff.mp (e.symm ▸ div_pos (mul_pos p.pR l) p.pu)
theorem bn : p.b ≠ 0 := by
  have e := p.bv
  have l : 0 < 1-p.v := by linarith [p.gap,p.pu]
  exact sq_pos_iff.mp (e.symm ▸ div_pos (mul_pos p.pR l) p.pv)

theorem extremal : p.f*p.R*(p.A+p.B) = p.A*p.B := by
  rw [p.feq,p.Aeq,p.Beq]
  field_simp [p.pw.ne',p.pR.ne',p.pu.ne',p.pv.ne']
  unfold w
  ring

theorem derivative (l a b mass y : ℝ) :
    HasDerivAt (polynomial l a b mass)
      (-l*(y+a^2)*(y+b^2)+(1-l*y)*((y+a^2)+(y+b^2))-mass) y := by
  have d := hasDerivAt_id' y
  refine (((((d.const_mul l).const_sub 1).fun_mul (d.add_const (a^2))).fun_mul
    (d.add_const (b^2))).fun_sub (d.const_mul mass)).congr_deriv ?_
  ring

theorem physical : Physical p.l p.r p.a p.b p.mass := by
  refine ⟨p.neg,p.pr,p.pC,p.pD,?_,(derivative _ _ _ _ _).congr_deriv ?_⟩
  · change p.f*p.A*p.B-p.mass*p.R=0
    rw [mass,div_mul_cancel₀ _ p.pR.ne',sub_self]
  change -p.l*p.A*p.B+p.f*(p.A+p.B)-p.mass = 0
  rw [mass]
  field_simp [p.pR.ne']
  have e : p.f = 1-p.l*p.R := rfl
  linear_combination p.extremal - p.A*p.B*e

theorem factor (y : ℝ) :
    polynomial p.l p.a p.b p.mass y =
      (y-p.R)^2 * (1-p.l*(2*p.R+p.a^2+p.b^2+y)) := by
  have e := p.extremal
  have h := p.pR.ne'
  unfold polynomial mass f A B at *
  field_simp [h]
  linear_combination (y-p.R)*e

#print axioms physical
#print axioms factor
end Horizon
end PC3461.Kerr
end
