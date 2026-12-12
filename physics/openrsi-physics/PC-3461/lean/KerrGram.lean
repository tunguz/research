import KerrAngular

/- Recover the constant volume coordinate and the complete angular
Gram matrix from the original Kerr--Schild block, not just the
length of the angular shift. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace PC3461.Kerr.Horizon
open Global
variable (p : Horizon) {x : ℝ}

def e₁₀ : Plane := ![1,0]
def e₀₁ : Plane := ![0,1]
def determinant (x : ℝ) :=
  p.H x e₁₀ e₁₀*p.H x e₀₁ e₀₁ - p.H x e₁₀ e₀₁ ^ 2

theorem determinant_eq (hx : x ∈ I) :
    p.determinant x = p.A*p.B*z x*y x/(p.C*p.D)*
      (1+p.mass/p.U x*(p.a^2*z x/(p.C*p.A)+p.b^2*y x/(p.D*p.B))) := by
  simp [determinant,e₁₀,e₀₁,H,one]
  field_simp [p.pA.ne',p.pB.ne',p.pC.ne',p.pD.ne',(p.pU hx).ne']
  ring

theorem radial_eq (hx : x ∈ I) :
    p.Q x/p.G x = 4*p.Δ x*(1-x^2)/p.U x := by
  rw [p.radial,p.Δeq,p.Ueq]
  field_simp [p.pu.ne',p.pv.ne',p.pR.ne',p.pw.ne',(p.pg hx).ne']

theorem volume (hx : x ∈ I) :
    p.Jdet^2*p.determinant x = p.Q x/p.G x := by
  have e : 1+p.mass/p.U x*(p.a^2*z x/(p.C*p.A)+p.b^2*y x/(p.D*p.B)) =
      p.A*p.B*p.Δ x/(p.R*p.U x*p.C*p.D) := by
    rw [mass]
    field_simp [p.pR.ne',p.pA.ne',p.pB.ne',(p.pU hx).ne',p.pC.ne',p.pD.ne']
    unfold Δ U f A B C D z y
    ring
  rw [p.determinant_eq hx,e,p.radial_eq hx,Jdet]
  field_simp [p.pR.ne',p.pA.ne',p.pB.ne',(p.pU hx).ne',p.pC.ne',p.pD.ne']
  unfold R y z
  ring

theorem matrix (x : ℝ) (u v : Plane) :
    p.H x u v = p.H x e₁₀ e₁₀*u 0*v 0 + p.H x e₀₁ e₀₁*u 1*v 1 +
      p.H x e₁₀ e₀₁*(u 0*v 1+u 1*v 0) := by
  simp [H,one,e₁₀,e₀₁]
  ring

theorem symmetric (x : ℝ) (u v : Plane) : p.H x u v = p.H x v u := by unfold H; ring

theorem Hss (hx : x ∈ I) : p.H x p.second p.second =
    p.Q x/p.G x/p.P x+p.P x*p.ω x^2 := by
  have e : p.H x p.e p.e*p.H x p.second p.second-p.H x p.e p.second^2 =
      (p.e 0*p.second 1)^2*p.determinant x := by
    rw [p.matrix _ p.e p.e,p.matrix _ p.second p.second,p.matrix _ p.e p.second,
      show p.second 0=0 from rfl,determinant]
    ring
  rw [p.jac,p.volume hx,p.Hee hx,p.Hes hx] at e
  field_simp [(p.pp hx).ne']
  linear_combination e

def sign := if p.k < 0 then (-1:ℝ) else 1
theorem sign_sq : p.sign^2=1 := by unfold sign; split <;> norm_num
theorem sign_mul : p.sign*p.k = |p.k| := by
  unfold sign
  split
  · next e => rw [neg_one_mul,abs_of_neg e]
  next e => rw [abs_of_nonneg (le_of_not_gt e),one_mul]

def shear (x : ℝ) := p.sign*p.ω x
def data := horizonData p.G p.P (fun x => p.Q x/p.G x) p.shear

def toPhysical (u : Plane) := u 0 • p.e+(p.sign*u 1) • p.second

theorem angular (hx : x ∈ I) (u v : Plane) :
    LensAxes.pair p.data x u v = p.H x (p.toPhysical u) (p.toPhysical v) := by
  have e : p.H x (p.toPhysical u) (p.toPhysical v) =
      p.H x p.e p.e*u 0*v 0 + p.sign*p.H x p.e p.second*(u 0*v 1+u 1*v 0) +
      p.sign^2*p.H x p.second p.second*u 1*v 1 := by
    rw [p.matrix _ (p.toPhysical u),p.matrix _ p.e p.e,p.matrix _ p.e p.second,
      p.matrix _ p.second p.second]
    simp only [toPhysical,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,p.Hee hx,p.Hes hx,p.Hss hx]
  simp [LensAxes.pair,data,horizonData,OrbitData.gram,Matrix.mulVec_apply_eq_sum,
    dotProduct,Fin.sum_univ_two,shear,mul_pow,p.sign_sq]
  ring

#print axioms radial_eq
#print axioms volume
#print axioms Hss
#print axioms angular
end PC3461.Kerr.Horizon
end
