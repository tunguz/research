import NullConnection
import NullDual

/- Every lowered curvature component needed in the spatial and mixed traces, including both negative quadratic contributions. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Null
open PC3461.Field Intrinsic Section
variable {c : Components} {x : Domain}

open AdSGeometry Global

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2600000
open AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] Ricci.i₁ Ricci.i₁' Ricci.i₂ Ricci.i₂'

variable {b : AdSGeometry.Chart} {y : E} {B : Domain → ℝ}
local notation "χ" => Original.args

namespace Frame
variable (h : Frame b c B y)
include h

theorem hg (i j : Idx) : b.g y (H c (χ y)) (Gamma c (χ y) i j) =
    ∑ k, c.Γ (χ y) k i j * c.h (χ y) k := by
  simp only [Gamma,map_sum,map_smul,smul_eq_mul,h.hz]

theorem gg (a i b' j : Idx) : b.g y (Gamma c (χ y) a j) (Gamma c (χ y) i b') =
    ∑ k, low c (χ y) k j a * c.Γ (χ y) k b' i := by
  have e (u w : Idx) : Gamma c (χ y) u w=Gamma c (χ y) w u := by
    apply Finset.sum_congr rfl
    intro k _
    rw [h.spatial.Γ_sym]
  rw [e a j,e i b']
  conv_lhs =>
    arg 2
    unfold Gamma
  simp only [map_sum,map_smul,smul_eq_mul,h.gamma]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem space (a i k j : Idx) :
    Ricci.R b y (Z a) (Z i) (Z k) (Z j)=spatialR c (χ y) a i k j := by
  rw [(Ricci.formula h.smooth h.rank).curvature]
  simp only [h.spatial2,h.czz,h.gg,spatialR,h.spatial.Γ_sym _ j i]

theorem ti (i j : Idx) : Ricci.R b y T (Z i) M (Z j)=cross c (χ y) i j := by
  rw [(Ricci.formula h.smooth h.rank).curvature,h.smooth.symm M (Z i),h.zmtz,
    h.dT,h.sym _ _ T M,h.dM,h.dT,h.ctz,h.comm (Z i) M,h.cmz,h.ctm,h.czz]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,h.tm,h.hg,cross,Components.cov]
  ring

theorem mi (i j : Idx) : Ricci.R b y M (Z i) T (Z j)=cross c (χ y) j i := by
  rw [(Ricci.formula h.smooth h.rank).curvature,h.dM,h.sym _ _ (Z i) T,h.zmtz,
    h.dM,h.smooth.symm T M,h.dT,h.cmz,h.comm (Z i) T,h.ctz,h.comm M T,h.ctm,
    h.comm (Z i) (Z j),h.czz]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,h.here.m,v_t,h.hg,cross,Components.cov]
  ring

theorem itm (i j : Idx) : Ricci.R b y (Z i) T (Z j) M=cross c (χ y) i j := by
  rw [(Ricci.formula h.smooth h.rank).curvature,h.dT,h.smooth.symm M (Z i),h.zmtz,
    h.dT,h.sym _ _ T M,h.dM,h.comm (Z i) M,h.cmz,h.ctz,h.czz,h.ctm]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,h.here.m,v_t,
    h.here.sym (Gamma _ _ _ _) (H _ _),h.hg,cross,Components.cov]
  ring

theorem ttmm : Ricci.R b y T T M M=0 := by
  rw [(Ricci.formula h.smooth h.rank).curvature]
  ring

theorem mttm : Ricci.R b y M T T M=B (χ y)-normH c (χ y)/4 := by
  rw [(Ricci.formula h.smooth h.rank).curvature,h.dT,h.mmtt,h.dT,h.smooth.symm T M,h.dT,
    h.cmm,h.comm M T,h.ctm]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,h.hh,map_zero,LinearMap.zero_apply]
  ring

end Frame

#print axioms Frame.space
#print axioms Frame.ti
#print axioms Frame.mi
#print axioms Frame.itm
#print axioms Frame.ttmm
#print axioms Frame.mttm
end PC3461.Null
end
