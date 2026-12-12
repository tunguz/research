import RicciCalculation

/- Logarithmic derivatives u, v, w refer to G, P, Q. Only the xx
component needs the vanishing scalar energy. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global
structure Equations (j : Values) (u v w U V W : ℝ) : Prop where
  b : j.b = 1/(j.a*j.p)
  g1 : j.g1 = j.g*u
  p1 : j.p1 = j.p*v
  a1 : j.a1 = j.a*(u-w)
  b1 : j.b1 = j.b*(w-u-v)
  g2 : j.g2 = j.g*(u^2+U)
  p2 : j.p2 = j.p*(v^2+V)
  a2 : j.a2 = j.a*((u-w)^2+U-W)
  b2 : j.b2 = j.b*((w-u-v)^2+W-U-V)
  twist : j.t1 = -(u+2*v)*j.t
  flux : U = (j.p/j.g-2+2*j.g)*j.a/j.g-w*u
  angular : V = (j.g*j.p^2*j.t^2-j.p/j.g+2*j.g)*j.a/j.g-w*v
  acc : W = (6*j.g-2)*j.a/j.g-w^2
  energy : w*(2*u+v)-(u^2+u*v+v^2) = (j.p/j.g+j.g*j.p^2*j.t^2+6*j.g-4)*j.a/j.g

variable {j : Values} {u v w U V W : ℝ}

theorem Equations.components (h : Equations j u v w U V W)
    (g : 0 < j.g) (a : 0 < j.a) (p : 0 < j.p) :
    j.lr = -j.g ∧ j.xx = -j.a ∧ j.ee = -j.p ∧ j.kk = -j.b ∧ j.ek = 0 := by
  constructor
  · rw [Values.lr,h.g1,h.a1,h.p1,h.b1,h.g2,h.b,h.flux]
    field_simp
    ring
  constructor
  · rw [Values.xx,h.a1,h.g1,h.p1,h.b1,h.g2,h.p2,h.b2,h.b,h.flux,h.acc,h.angular]
    have e := h.energy
    field_simp at e ⊢
    linear_combination 4*e
  constructor
  · rw [Values.ee,h.g1,h.a1,h.p1,h.b1,h.p2,h.b,h.angular]
    field_simp
    ring
  constructor
  · rw [Values.kk,h.g1,h.a1,h.p1,h.b1,h.b2,h.b,h.flux,h.acc,h.angular]
    field_simp
    ring
  rw [Values.ek,h.g1,h.a1,h.p1,h.b1,h.b,h.twist]
  field_simp
  ring

theorem Equations.trace (h : Equations j u v w U V W)
    (g : 0 < j.g) (a : 0 < j.a) (p : 0 < j.p) (y z : E) :
    j.trace y z = -j.metric y z := by
  obtain ⟨lr,xx,ee,kk,ek⟩ := h.components g a p
  have lx : j.lx = 0 := by unfold Values.lx; field_simp; ring
  have xe : j.xe = 0 := by unfold Values.xe; field_simp; ring
  have xk : j.xk = 0 := by unfold Values.xk; field_simp; ring
  rw [j.expanded,lr,xx,ee,kk,ek,lx,xe,xk]
  unfold Values.metric entry
  ring

#print axioms Equations.components
#print axioms Equations.trace
end PC3461.Ricci
end
