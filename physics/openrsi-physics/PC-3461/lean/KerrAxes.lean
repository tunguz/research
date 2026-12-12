import KerrOrbit

/- The original azimuths have exactly the regular periods. With
x = cos(2θ), it is the second azimuth that collapses at the left
endpoint of the normalized interval. -/
open Set Filter Topology BiaxialHorizon Matrix
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Kerr.Horizon
open Global

variable (p : Horizon) {x : ℝ}

def basis : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofBijective
    (show Plane →ₗ[ℝ] Plane from
      { toFun := p.toPhysical
        map_add' := by intro a b; unfold toPhysical; rw [Pi.add_apply,Pi.add_apply,mul_add]; module
        map_smul' := by intro c a; simp [toPhysical]; module }) (by
      have e : Function.Injective p.toPhysical := by
        intro a b eq
        have l := congrFun eq 0
        have r := congrFun eq 1
        simp only [toPhysical,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
          show p.second 0=0 from rfl,mul_zero,add_zero] at l r
        have nz := p.jac.trans_ne p.pJ.ne'
        have l' := mul_right_cancel₀ (left_ne_zero_of_mul nz) l
        rw [l',add_right_inj] at r
        have hn : p.sign ≠ 0 := by intro h; have hs := p.sign_sq; rw [h] at hs; norm_num at hs
        have r' := mul_left_cancel₀ hn (mul_right_cancel₀ (right_ne_zero_of_mul nz) r)
        ext i
        fin_cases i
        · exact l'
        exact r'
      exact ⟨e,LinearMap.surjective_of_injective e⟩)

theorem undo (u : Plane) : p.toPhysical (p.basis.symm u) = u := p.basis.apply_symm_apply u

theorem polar_derivative (hx : x ∈ I) (he : x^2=1) :
    derivWithin p.data.determinant I x = -8*x*(p.Δ x/p.U x) := by
  let R := fun y => p.Δ y/p.U y
  have d : DifferentiableAt ℝ R x := by
    have u : DifferentiableAt ℝ p.U x := by unfold U y z; fun_prop
    exact ((differentiableAt_const p.f).add (u.const_mul p.l)).div u (p.pU hx).ne'
  have q := ((((hasDerivAt_id' x).fun_pow 2).const_sub 1).const_mul 4).fun_mul d.hasDerivAt
  have m : EqOn p.data.determinant (fun x => 4*(1-x^2)*R x) I := by
    intro t ht
    rw [p.det ht,p.radial_eq ht]; unfold R
    ring
  rw [derivWithin_congr m (m hx),q.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc p.system.ordered x hx),he]
  unfold R
  ring

theorem slope {u : Plane} {l : ℝ} (hx : x ∈ I)
    (h : HasDerivAt (fun t => p.H t u u) l x) :
    derivWithin (p.data.axisNormSquared (p.basis.symm u)) I x = l := by
  have e : EqOn (p.data.axisNormSquared (p.basis.symm u)) (fun t => p.H t u u) I := by
    intro t ht
    exact (p.angular ht _ _).trans (by rw [p.undo])
  rw [derivWithin_congr e (e hx)]
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc p.system.ordered x hx)

theorem collapse {u : Plane} (hx : x ∈ I) (h : ∀ t, p.H x t u = 0) :
    (p.data.gram x).mulVec (p.basis.symm u) = 0 := by
  ext i
  have eq := p.angular hx (Pi.single i 1) (p.basis.symm u)
  rw [p.undo,h] at eq
  simpa [LensAxes.pair] using eq

theorem axisL : RegularAxis (-1) 1 (-1) p.data (p.basis.symm e₀₁) := by
  have hx : (-1:ℝ) ∈ I := by norm_num
  have e : p.U (-1) = p.B := by norm_num [U,y,z]
  have a : p.Δ (-1) = p.D := by rw [Δ,e]; unfold D B f; ring
  have d : HasDerivAt (fun x => p.H x e₀₁ e₀₁) (p.B/(2*p.D)) (-1) := by
    have q : DifferentiableAt ℝ p.U (-1) := by unfold U y z; fun_prop
    have v := (hasDerivAt_const (-1) p.mass).fun_div q.hasDerivAt (p.pU hx).ne'
    have b := ((hasDerivAt_id' (-1:ℝ)).const_add 1).div_const 2
    have t := (b.const_mul p.b).div_const p.D
    simp only [H,one,e₀₁,cons_val_zero,cons_val_one,mul_zero,mul_one,zero_add]
    refine (((b.const_mul p.B).div_const p.D).fun_add ((v.fun_mul t).fun_mul t)).congr_deriv ?_
    ring
  refine ⟨p.frame.axis_left.positive_trace,p.collapse hx (fun t => ?_),?_⟩
  · norm_num [H,one,e₀₁,y]
  rw [p.slope hx d,p.polar_derivative hx (by norm_num),e,a]
  field_simp [p.pB.ne',p.pD.ne']
  norm_num

theorem axisR : RegularAxis (-1) 1 1 p.data (p.basis.symm e₁₀) := by
  have hx : (1:ℝ) ∈ I := by norm_num
  have e : p.U 1 = p.A := by norm_num [U,y,z]
  have a : p.Δ 1 = p.C := by rw [Δ,e]; unfold C A f; ring
  have d : HasDerivAt (fun x => p.H x e₁₀ e₁₀) (-p.A/(2*p.C)) 1 := by
    have q : DifferentiableAt ℝ p.U 1 := by unfold U y z; fun_prop
    have v := (hasDerivAt_const (1:ℝ) p.mass).fun_div q.hasDerivAt (p.pU hx).ne'
    have b := ((hasDerivAt_id' (1:ℝ)).const_sub 1).div_const 2
    have t := (b.const_mul p.a).div_const p.C
    simp only [H,one,e₁₀,cons_val_zero,cons_val_one,mul_zero,mul_one,add_zero]
    refine (((b.const_mul p.A).div_const p.C).fun_add ((v.fun_mul t).fun_mul t)).congr_deriv ?_
    ring
  refine ⟨p.frame.axis_right.positive_trace,p.collapse hx (fun t => ?_),?_⟩
  · norm_num [H,one,e₁₀,z]
  rw [p.slope hx d,p.polar_derivative hx (by norm_num),e,a]
  field_simp [p.pA.ne',p.pC.ne']
  norm_num

#print axioms basis
#print axioms polar_derivative
#print axioms axisL
#print axioms axisR
end PC3461.Kerr.Horizon
end
