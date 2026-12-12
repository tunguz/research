import RicciScalars

/- First and second directional derivatives. In particular both the
angular shear and the base-dependent connection are differentiated. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global
namespace ProfileData

variable {F : ProfileData} {x : E} {f : ℝ → ℝ}

theorem ray_scalar (h : ContDiffAt ℝ 2 f (ξ x)) (p : E) :
    HasDerivAt (fun t => f (ξ (ray x p t))) (deriv f (ξ x)*ξ p) 0 := by
  have d := (h.differentiableAt (by norm_num)).hasDerivAt
  exact d.comp_of_eq 0 (proj ξ (ray_d x p)) (by simp)

theorem ray_scalar' (h : ContDiffAt ℝ 2 f (ξ x)) (p : E) :
    HasDerivAt (fun t => deriv f (ξ (ray x p t))) (deriv (deriv f) (ξ x)*ξ p) 0 := by
  have d := ((h.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  exact d.comp_of_eq 0 (proj ξ (ray_d x p)) (by simp)

theorem alpha_d (h : F.Good (ξ x)) (p u : E) :
    HasDerivAt (fun t => F.α (ray x p t) u)
      (deriv F.om (ξ x)*ξ p*η u+r p*v u) 0 :=
  (((ray_scalar h.2.2.2.2 p).mul_const (η u)).const_add (θ u)).fun_add
    ((proj r (ray_d x p)).mul_const (v u))

theorem base_d (p u w : E) : HasDerivAt (fun t => baseTerm (ray x p t) u w)
    (-2*r x*r p*v u*v w) 0 := by
  refine (((((proj r (ray_d x p)).pow 2).mul_const (v u)).mul_const (v w)).const_sub
    (v u*r w+r u*v w)).congr_deriv ?_
  simp

theorem derivative (h : F.Good (ξ x)) (d u w : E) :
    HasDerivAt (fun t => F.g0 (ray x d t) u w) (F.g1 x d u w) 0 := by
  have g := (ray_scalar h.1 d).fun_mul (base_d (x:=x) d u w)
  have a := ((ray_scalar h.2.1 d).mul_const (ξ u)).mul_const (ξ w)
  have p := ((ray_scalar h.2.2.1 d).fun_mul (alpha_d h d u)).fun_mul (alpha_d h d w)
  have b := ((ray_scalar h.2.2.2.1 d).mul_const (η u)).mul_const (η w)
  refine (((g.fun_add a).fun_add p).fun_add b).congr_deriv ?_
  simp only [ray_zero,g1]
  ring

theorem derivative₂ (h : F.Good (ξ x)) (l d u w : E) :
    HasDerivAt (fun t => F.g1 (ray x l t) d u w) (F.g2 x l d u w) 0 := by
  have g := (ray_scalar' h.1 l).fun_mul (base_d (x:=x) l u w)
  have a := ((ray_scalar' h.2.1 l).mul_const (ξ u)).mul_const (ξ w)
  have p := ((ray_scalar' h.2.2.1 l).fun_mul (alpha_d h l u)).fun_mul (alpha_d h l w)
  have b := ((ray_scalar' h.2.2.2.1 l).mul_const (η u)).mul_const (η w)
  have p₁ := ray_scalar h.2.2.1 l
  have t := (p₁.fun_mul (ray_scalar' h.2.2.2.2 l)).fun_mul
    (((alpha_d h l u).mul_const (η w)).fun_add ((alpha_d h l w).const_mul (η u)))
  have r₁ := ((((ray_scalar h.1 l).const_mul (-2)).fun_mul
    (proj r (ray_d x l))).mul_const (v u)).mul_const (v w)
  have r₂ := p₁.fun_mul (((alpha_d h l u).mul_const (v w)).fun_add
    ((alpha_d h l w).const_mul (v u)))
  refine ((((((g.fun_add a).fun_add p).fun_add b).fun_add t).const_mul (ξ d)).fun_add
    ((r₁.fun_add r₂).const_mul (r d))).congr_deriv ?_
  simp only [ray_zero,g2,Values.second,Values.dr,entry,baseTerm,base,cross,mixed,slope,
    rep,frame,α,values,v,r,ξ,θ,η,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
  ring

#print axioms derivative
#print axioms derivative₂
end ProfileData
end PC3461.Ricci
end
