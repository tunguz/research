import NullTrace
import OriginalEinstein

/- A null pair and three spatial coordinate vectors. The metric entries are required on a neighborhood, with the radius zero only at the evaluation point. -/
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

def Z : Idx → E := fun i => i.elim (0,0,1,0,0) ![e,(0,0,0,0,1)]

@[simp] theorem arg_z (i : Idx) : χ (Z i)=Intrinsic.basis i := by
  rw [Original.vectors]
  cases i
  · simp [Z,ξ,θ,η]
  rename_i i
  fin_cases i <;> simp [Z,e,ξ,θ,η]

@[simp] theorem v_z (i : Idx) : v (Z i)=0 := by
  cases i
  · rfl
  rename_i i
  fin_cases i <;> rfl

@[simp] theorem r_z (i : Idx) : r (Z i)=0 := by
  cases i
  · rfl
  rename_i i
  fin_cases i <;> rfl

@[simp] theorem arg_t : χ T=0 := by rw [Original.vectors]; simp [T,ξ,θ,η]
@[simp] theorem arg_m : χ M=0 := by rw [Original.vectors]; simp [M,ξ,θ,η]
@[simp] theorem v_t : v T=1 := rfl
@[simp] theorem r_t : r T=0 := rfl

theorem ext {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (f g : E →ₗ[ℝ] Y)
    (ht : f T=g T) (hm : f M=g M) (hz : ∀ i, f (Z i)=g (Z i)) (w : E) : f w=g w := by
  have h (i : Fin 5) : f (Ricci.basis i)=g (Ricci.basis i) := by
    fin_cases i
    · exact ht
    · exact hm
    · exact hz none
    · exact hz (some 0)
    exact hz (some 1)
  rw [← Ricci.decompose w]
  simp only [map_sum,map_smul,h]

structure Entries (b : AdSGeometry.Chart) (c : Components) (B : Domain → ℝ) (y : E) : Prop where
  sym : ∀ u w, b.g y u w = b.g y w u
  m : ∀ u, b.g y M u=v u
  tt : b.g y T T=r y^2*B (χ y)
  tz : ∀ i, b.g y T (Z i)=r y*c.h (χ y) i
  zz : ∀ i j, b.g y (Z i) (Z j)=c.g (χ y) i j

structure Frame (b : AdSGeometry.Chart) (c : Components) (B : Domain → ℝ) (y : E) : Prop where
  zero : r y=0
  spatial : Regular c (χ y)
  smooth : Smooth b y
  rank : Ricci.Nonsingular b y
  near : ∀ᶠ z in 𝓝 y, Entries b c B z

theorem Entries.eq {z : E} (h : Entries b c B y) (l : Entries b c B z)
    (hy : r y=r z) (e : χ y=χ z) : b.g y=b.g z := by
  have tm : b.g y T M=b.g z T M := by rw [h.sym,l.sym T,h.m,l.m]
  have zm (i) : b.g y (Z i) M=b.g z (Z i) M := by rw [h.sym,l.sym (Z i),h.m,l.m]
  apply LinearMap.ext
  apply Null.ext
  · apply LinearMap.ext
    exact Null.ext _ _ (by rw [h.tt,l.tt,hy,e]) tm (fun i => by rw [h.tz,l.tz,hy,e])
  · exact LinearMap.ext fun i => (h.m i).trans (l.m i).symm
  intro i
  apply LinearMap.ext
  exact Null.ext _ _ (by rw [h.sym,l.sym (Z i),h.tz,l.tz,hy,e]) (zm i)
    (fun j => by rw [h.zz,l.zz,e])

#print axioms arg_z
#print axioms ext
#print axioms Entries.eq
end PC3461.Null
end
