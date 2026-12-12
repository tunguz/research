import KerrData

/- Recover the bounded parameters directly from the two root tests.
Conversely a dimensionless pair determines a radius and both real
spin magnitudes at every negative Einstein constant. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Kerr
variable {l r a b mass : ℝ}

theorem Physical.parameters (p : Physical l r a b mass) :
    ∃ k : Horizon, k.l = l ∧ k.r = r ∧ k.a = a ∧ k.b = b ∧ k.mass = mass := by
  let R := r^2
  let A := R+a^2
  let B := R+b^2
  let f := 1-l*R
  let u := R/A
  let v := R/B
  have pr := p.radius
  have hl := p.ads
  have hr : 0 < R := by unfold R; positivity
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hf : 1 < f := by unfold f; linarith [mul_neg_of_neg_of_pos hl hr]
  have pu : 0 < u := div_pos hr ha
  have pv : 0 < v := div_pos hr hb
  have hm : f*A*B = mass*R := sub_eq_zero.mp p.root
  have eq : -l*A*B + f*(A+B)-mass = 0 := (Horizon.derivative _ _ _ _ _).unique p.double
  have ext : f*R*(A+B) = A*B := by
    have e : f = 1-l*R := rfl
    linear_combination R*eq - hm + A*B*e
  have one : f*(u+v) = 1 := by
    unfold u v
    field_simp
    linear_combination ext
  have gap : u+v < 1 := by nlinarith [mul_pos (sub_pos.mpr hf) (add_pos pu pv)]
  have d : 0 < u-(1-(u+v)) := by
    have e : u-(1-(u+v)) = (1+l*a^2)*u*(u+v) := by
      have e₀ : (1+l*a^2)*u = f*u+l*R := by
        unfold f u A
        unfold A at ha
        field_simp
        ring
      rw [e₀]
      have e₁ : f = 1-l*R := rfl
      linear_combination (1-u)*one - (u+v)*e₁
    rw [e]
    exact mul_pos (mul_pos p.xi₁ pu) (add_pos pu pv)
  have h : 0 < v-(1-(u+v)) := by
    have e : v-(1-(u+v)) = (1+l*b^2)*v*(u+v) := by
      have e₀ : (1+l*b^2)*v = f*v+l*R := by
        unfold f v B
        unfold B at hb
        field_simp
        ring
      rw [e₀]
      have e₁ : f = 1-l*R := rfl
      linear_combination (1-v)*one - (u+v)*e₁
    rw [e]
    exact mul_pos (mul_pos p.xi₂ pv) (add_pos pu pv)
  have sa : a^2*u = R*(1-u) := by
    unfold u
    field_simp
    unfold A
    ring
  have sb : b^2*v = R*(1-v) := by
    unfold v
    field_simp
    unfold B
    ring
  let k : Horizon := ⟨r,a,b,u,v,pr,pu,pv,gap,sub_pos.mp d,sub_pos.mp h,sa,sb⟩
  have kl : k.l = l := by
    change -(1-(u+v))/(R*(u+v)) = l
    rw [div_eq_iff (mul_pos hr (add_pos pu pv)).ne']
    unfold f at one
    linarith
  refine ⟨k,kl,rfl,rfl,rfl,?_⟩
  rw [Horizon.mass,Horizon.f,kl]
  exact (div_eq_iff hr.ne').mpr hm

theorem physical_iff :
    Physical l r a b mass ↔
      ∃ k : Horizon, k.l = l ∧ k.r = r ∧ k.a = a ∧ k.b = b ∧ k.mass = mass := by
  refine ⟨Physical.parameters,?_⟩
  rintro ⟨p,rfl,rfl,rfl,rfl,rfl⟩
  exact p.physical

theorem realize {u v Λ : ℝ} (hl : Λ < 0) (pu : 0 < u) (pv : 0 < v) (gap : u+v < 1)
    (l : 1-(u+v)<u) (h : 1-(u+v)<v) : ∃ p : Horizon, p.Λ = Λ ∧ p.u = u ∧ p.v = v := by
  let R := 4*(1-(u+v))/(-Λ*(u+v))
  have pr : 0 < R := div_pos (mul_pos (by norm_num) (sub_pos.mpr gap))
    (mul_pos (neg_pos.mpr hl) (add_pos pu pv))
  let r := Real.sqrt R
  let a := Real.sqrt (R*(1-u)/u)
  let b := Real.sqrt (R*(1-v)/v)
  have er : r^2 = R := Real.sq_sqrt pr.le
  have ea : a^2*u = r^2*(1-u) := by
    rw [er,show a^2 = _ from Real.sq_sqrt (div_pos (mul_pos pr (by linarith : 0<1-u)) pu).le,
      div_mul_cancel₀ _ pu.ne']
  have eb : b^2*v = r^2*(1-v) := by
    rw [er,show b^2 = _ from Real.sq_sqrt (div_pos (mul_pos pr (by linarith : 0<1-v)) pv).le,
      div_mul_cancel₀ _ pv.ne']
  refine ⟨⟨r,a,b,u,v,Real.sqrt_pos.mpr pr,pu,pv,gap,l,h,ea,eb⟩,?_,rfl,rfl⟩
  change 4*(-(1-(u+v))/(r^2*(u+v))) = Λ
  rw [er]
  unfold R
  field_simp [hl.ne,(add_pos pu pv).ne',(sub_pos.mpr gap).ne']

#print axioms physical_iff
#print axioms realize
end PC3461.Kerr
end
