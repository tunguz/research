import NullSecond

/- Explicit inverse spatial frame, metric dual of the horizon form, and spatial Christoffel vectors. -/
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

def raised (c : Components) (x : Domain) (i : Idx) :=
  ∑ k, (c.g x)⁻¹ i k • Z k

def H (c : Components) (x : Domain) :=
  ∑ k, c.h x k • raised c x k

def Gamma (c : Components) (x : Domain) (i j : Idx) :=
  ∑ k, c.Γ x k i j • Z k

namespace Frame
variable (h : Frame b c B y)
include h

theorem eq {v w : E} (t : b.g y v T = b.g y w T) (m : b.g y v M = b.g y w M)
    (z : ∀ i, b.g y v (Z i) = b.g y w (Z i)) : v=w :=
  h.rank.ext (Null.ext _ _ t m z)

theorem zt (i) : b.g y (Z i) T=0 := by rw [h.here.sym,h.tz]
theorem zm (i) : b.g y (Z i) M=0 := by rw [h.here.sym,h.here.m,v_z]
theorem tm : b.g y T M=1 := by rw [h.here.sym,h.here.m,v_t]

theorem raise_t (i) : b.g y (raised c (χ y) i) T=0 := by
  simp [raised,map_smul,LinearMap.smul_apply,h.zt]

theorem raise_m (i) : b.g y (raised c (χ y) i) M=0 := by
  simp [raised,map_smul,LinearMap.smul_apply,h.zm]

theorem raise_z (i j) : b.g y (raised c (χ y) i) (Z j) = if i=j then 1 else 0 := by
  simp only [raised,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,h.here.zz,h.spatial.inverse]

theorem ht : b.g y (H c (χ y)) T=0 := by
  simp [H,map_smul,LinearMap.smul_apply,h.raise_t]

theorem hm : b.g y (H c (χ y)) M=0 := by
  simp [H,map_smul,LinearMap.smul_apply,h.raise_m]

theorem hz (i) : b.g y (H c (χ y)) (Z i)=c.h (χ y) i := by
  simp only [H,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,h.raise_z,
    mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem hh : b.g y (H c (χ y)) (H c (χ y))=normH c (χ y) := by
  conv_lhs =>
    arg 2
    unfold H
    simp only [raised]
  simp only [map_sum,map_smul,smul_eq_mul,h.hz,Finset.mul_sum]
  unfold normH trace
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem gamma (i j k) : b.g y (Gamma c (χ y) i j) (Z k)=low c (χ y) k i j := by
  rw [h.here.sym]
  simp only [Gamma,map_sum,map_smul,smul_eq_mul,h.here.zz,← lower h.spatial.inv k i j]
  apply Finset.sum_congr rfl
  intros
  ring
end Frame

#print axioms Frame.eq
#print axioms Frame.raise_z
#print axioms Frame.hz
#print axioms Frame.hh
#print axioms Frame.gamma
end PC3461.Null
end
