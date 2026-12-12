import RicciData

/- The regular metric as functions of one variable in the moving coframe. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global

structure ProfileData where
  g : ℝ → ℝ
  a : ℝ → ℝ
  p : ℝ → ℝ
  b : ℝ → ℝ
  om : ℝ → ℝ

namespace ProfileData
variable (F : ProfileData)

def fields (a : Space) : ProfileData :=
  ⟨a.G,fun t => a.G t/a.Q t,a.P,fun t => a.Q t/a.G t/a.P t,a.ω⟩

def values (x : E) : Values :=
  let z := ξ x
  ⟨F.g z,F.a z,F.p z,F.b z,deriv F.g z,deriv F.a z,deriv F.p z,deriv F.b z,
    deriv (deriv F.g) z,deriv (deriv F.a) z,deriv (deriv F.p) z,deriv (deriv F.b) z,
    deriv F.om z,deriv (deriv F.om) z,r x⟩

def rep (x : E) := frame (r x) (F.om (ξ x))
def baseTerm (x u w : E) := v u*r w+r u*v w-(r x)^2*v u*v w
def α (x u : E) := θ u+F.om (ξ x)*η u+r x*v u

def g0 (x u w : E) :=
  F.g (ξ x) * baseTerm x u w + F.a (ξ x)*ξ u*ξ w + F.p (ξ x)*F.α x u*F.α x w +
    F.b (ξ x)*η u*η w

def g1 (x d u w : E) :=
  ξ d * (deriv F.g (ξ x)*baseTerm x u w + deriv F.a (ξ x)*ξ u*ξ w +
    deriv F.p (ξ x)*F.α x u*F.α x w + deriv F.b (ξ x)*η u*η w +
    F.p (ξ x)*deriv F.om (ξ x)*(F.α x u*η w+η u*F.α x w)) +
  r d * (-2*F.g (ξ x)*r x*v u*v w+F.p (ξ x)*(F.α x u*v w+v u*F.α x w))

def g2 (x l d u w : E) := (F.values x).second (F.rep x l) (F.rep x d) (F.rep x u) (F.rep x w)

def Good (z : ℝ) : Prop := ContDiffAt ℝ 2 F.g z ∧ ContDiffAt ℝ 2 F.a z ∧
  ContDiffAt ℝ 2 F.p z ∧ ContDiffAt ℝ 2 F.b z ∧ ContDiffAt ℝ 2 F.om z

theorem eval0 (x u w : E) :
    F.g0 x u w = (F.values x).metric (F.rep x u) (F.rep x w) := by
  simp only [g0,Values.metric,entry,baseTerm,base,rep,frame,α,values,v,r,ξ,θ,η,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
  ring

theorem eval1 (x d u w : E) :
    F.g1 x d u w = (F.values x).first (F.rep x d) (F.rep x u) (F.rep x w) := by
  simp only [g1,Values.first,Values.dr,entry,baseTerm,base,cross,mixed,rep,frame,α,values,v,r,ξ,θ,η,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
  ring

variable {a : Space} {x : E}

theorem good (ha : Twisted a) (hx : x ∈ band) : (fields a).Good (ξ x) := by
  have h := Icc_mem_nhds hx.1 hx.2
  have g := (a.model.cg.contDiffAt h).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have p := (a.model.cp.contDiffAt h).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have q := (a.model.cq.contDiffAt h).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  exact ⟨g,g.div q (a.model.pq _ hx).ne',p,
    (q.div g (a.model.pg _ (Ioo_subset_Icc_self hx)).ne').div p
      (a.model.pp _ (Ioo_subset_Icc_self hx)).ne',
    (ha.smooth.contDiffAt h).of_le (by simp)⟩

theorem eval (fa : Full a) (hx : x ∈ band) (u w : E) :
    a.chart.g x u w = (fields a).g0 x u w := by
  have sq (z : E) : a.chart.g x z z = (fields a).g0 x z z := by
    have e := Disk.square fa hx (v z) (r z) (ξ z) ![θ z,η z]
    change a.chart.g x z z = Disk.warped _ _ _ _ _ _ _ at e
    rw [e]
    simp only [Disk.warped,Disk.rest,Disk.shear,Matrix.cons_val_zero,Matrix.cons_val_one,
      fields,g0,α,baseTerm,div_eq_mul_inv]
    rw [show X x = ξ x from rfl]
    ring
  have eq := sq (u+w)
  simp only [map_add,LinearMap.add_apply] at eq
  rw [sq u,sq w,fa.sym hx w u] at eq
  simp only [g0,α,baseTerm,map_add] at eq ⊢
  linear_combination eq/2

#print axioms eval
#print axioms eval1
#print axioms good
end ProfileData
end PC3461.Ricci
end
