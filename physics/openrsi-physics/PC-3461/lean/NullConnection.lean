import NullVectors

/- All components of the five-dimensional connection at the degenerate horizon, obtained from the coordinate Koszul identity. -/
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

theorem kos (u w z : E) : b.g y (Ricci.conn b y u w) z =
    (dg b y u w z + dg b y w u z - dg b y z u w)/2 := by
  have e := (Ricci.formula h.smooth h.rank).koszul u w z
  linarith

theorem comm (u w : E) : Ricci.conn b y u w=Ricci.conn b y w u := by
  apply h.rank.ext
  intro z
  rw [h.kos,h.kos,h.hood.sym z u w,add_comm]

theorem gt (i j : Idx) : b.g y (Gamma c (χ y) i j) T=0 := by
  simp [Gamma,map_smul,LinearMap.smul_apply,h.zt]

theorem gm (i j : Idx) : b.g y (Gamma c (χ y) i j) M=0 := by
  simp [Gamma,map_smul,LinearMap.smul_apply,h.zm]

theorem ctt : Ricci.conn b y T T=0 := by
  apply h.eq
  · simp only [h.kos, h.hood.time, map_zero, LinearMap.zero_apply]
    ring
  · simp only [h.kos, h.hood.time, h.hood.mtt, h.zero, map_zero, LinearMap.zero_apply]
    ring
  · intro j
    simp only [h.kos, h.hood.time, h.ztt, map_zero, LinearMap.zero_apply]
    ring

theorem cmm : Ricci.conn b y M M=0 := by
  apply h.eq
  · simp only [h.kos, h.hood.m, map_zero, LinearMap.zero_apply]
    ring
  · simp only [h.kos, h.hood.m, map_zero, LinearMap.zero_apply]
    ring
  · intro j
    simp only [h.kos, h.hood.m, map_zero, LinearMap.zero_apply]
    ring

theorem ctm : Ricci.conn b y T M=(1/2:ℝ) • H c (χ y) := by
  apply h.eq
  · simp only [h.kos, h.hood.time, h.hood.mtt, h.zero, map_smul, LinearMap.smul_apply, h.ht, smul_eq_mul]
    ring
  · simp only [h.kos, h.hood.time, h.hood.sym _ T M, h.hood.m, map_smul, LinearMap.smul_apply, h.hm, smul_eq_mul]
    ring
  · intro j
    simp only [h.kos, h.hood.time, h.hood.mtz, h.hood.sym _ T M, h.hood.m, map_smul, LinearMap.smul_apply, h.hz,
    smul_eq_mul]
    ring

theorem ctz (i : Idx) : Ricci.conn b y T (Z i)= -(c.h (χ y) i/2) • T := by
  apply h.eq
  · simp only [h.kos, h.hood.time, h.ztt, map_smul, LinearMap.smul_apply, h.tt, smul_eq_mul]
    ring
  · simp only [h.kos, h.hood.time, h.hood.sym _ T M, h.hood.m, h.hood.mtz, map_smul, LinearMap.smul_apply, h.tm,
    smul_eq_mul]
    ring
  · intro j
    simp only [h.kos, h.hood.time, h.ztz, map_smul, LinearMap.smul_apply, h.tz, smul_eq_mul]
    ring

theorem cmz (i : Idx) : Ricci.conn b y M (Z i)= (c.h (χ y) i/2) • M := by
  apply h.eq
  · simp only [h.kos, h.hood.sym _ (Z _) T, h.hood.mtz, h.hood.m, map_smul, LinearMap.smul_apply,
    h.here.m, v_t, smul_eq_mul]
    ring
  · simp only [h.kos, h.hood.sym _ (Z _) M, h.hood.m, map_smul, LinearMap.smul_apply, h.here.m, vM, smul_eq_mul]
    ring
  · intro j
    simp only [h.kos, h.hood.mzz, h.hood.m, map_smul, LinearMap.smul_apply, h.here.m, v_z, smul_eq_mul]
    ring

theorem czz (i l : Idx) : Ricci.conn b y (Z i) (Z l)=Gamma c (χ y) i l := by
  apply h.eq
  · simp only [h.kos, h.hood.sym _ (Z _) T, h.ztz, h.hood.time, h.gt]
    ring
  · simp only [h.kos, h.hood.sym _ (Z _) M, h.hood.m, h.hood.mzz, h.gm]
    ring
  · intro j
    simp only [h.kos, h.hood.zzz, h.gamma, low]

end Frame

#print axioms Frame.comm
#print axioms Frame.ctt
#print axioms Frame.cmm
#print axioms Frame.ctm
#print axioms Frame.ctz
#print axioms Frame.cmz
#print axioms Frame.czz
end PC3461.Null
end
