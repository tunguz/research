import RicciData

/- The full contraction in the pointwise null frame, before the field equations. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

namespace Values
open Global

variable (j : Values)

def lr := j.a1*j.g1/j.a^2/4 - j.b1*j.g1/j.a/j.b/4 - j.g1*j.p1/j.a/j.p/4 -
  j.g2/j.a/2 - j.g/j.g - j.p^2/j.g/j.p/2 + j.p/j.g

def xx := j.a1*j.b1/j.a/j.b/4 + j.a1*j.g1/j.a/j.g/2 + j.a1*j.p1/j.a/j.p/4 +
  j.b1^2/j.b^2/4 - j.b2/j.b/2 + j.p^2*j.t^2/j.b/j.p/2 - j.p*j.t^2/j.b +
  j.g1^2/j.g^2/2 - j.g2/j.g + j.p1^2/j.p^2/4 - j.p2/j.p/2

def ee := j.a1*j.p1/j.a^2/4 - j.b1*j.p1/j.a/j.b/4 + j.p^2*j.t^2/j.a/j.b/2 -
  j.g1*j.p1/j.a/j.g/2 + j.p1^2/j.a/j.p/4 - j.p2/j.a/2 - j.p^2/j.g^2/2

def ek := j.a1*j.p*j.t/j.a^2/4 + j.b1*j.p*j.t/j.a/j.b/4 -
  j.g1*j.p*j.t/j.a/j.g/2 + j.p*j.p1*j.t/j.a/j.p/4 - j.p*j.t1/j.a/2 - j.p1*j.t/j.a

def kk := j.a1*j.b1/j.a^2/4 + j.b1^2/j.a/j.b/4 - j.b1*j.g1/j.a/j.g/2 -
  j.b1*j.p1/j.a/j.p/4 - j.b2/j.a/2 + j.p^2*j.t^2/j.a/j.p/2 - j.p*j.t^2/j.a

def lx := j.R*j.g*j.g1/j.g^2 - j.R*j.g1/j.g
def xe := -j.p*j.p1/j.g/j.p/2 + j.p1/j.g/2
def xk := -j.p^2*j.t/j.g/j.p/2 + j.p*j.t/j.g/2

set_option maxRecDepth 8000 in
theorem expanded (u w : E) :
    j.trace u w = entry j.lr j.xx j.ee j.kk u w + j.ek*mixed u w +
      j.lx*(v u*ξ w+ξ u*v w) + j.xe*(ξ u*θ w+θ u*ξ w) + j.xk*(ξ u*η w+η u*ξ w) := by
  simp only [trace,four,inversePair,C,second,first,entry,base,mixed,cross,slope,dr,
    lr,xx,ee,ek,kk,lx,xe,xk,i,k,T,M,e,v,r,ξ,θ,η,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,
    div_eq_mul_inv]
  ring

end Values
#print axioms Values.expanded
end PC3461.Ricci
end
