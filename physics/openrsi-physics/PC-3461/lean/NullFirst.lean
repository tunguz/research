import NullFrame

/- First derivatives of the metric entries, computed before setting the null radius to zero. -/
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

def Neighborhood (b : AdSGeometry.Chart) (c : Components) (B : Domain → ℝ) (y : E) :=
  ∀ᶠ z in 𝓝 y, Entries b c B z

namespace Neighborhood
variable (h : Neighborhood b c B y)
include h

theorem reach (u : E) : ∀ᶠ t in 𝓝 (0:ℝ), Entries b c B (ray y u t) := by
  have d : Tendsto (ray y u) (𝓝 0) (𝓝 y) := by simpa using (ray_d y u).continuousAt.tendsto
  exact d.eventually h

theorem sym (u i j : E) : dg b y u i j=dg b y u j i :=
  by
    apply EventuallyEq.deriv_eq
    filter_upwards [h.reach u] with t ht using ht.sym _ _

theorem time (i j : E) : dg b y T i j=0 := by
  have s : (fun t => b.g (ray y T t) i j) =ᶠ[𝓝 (0:ℝ)] fun _ => b.g y i j := by
    filter_upwards [h.reach T] with t ht
    rw [ht.eq h.self_of_nhds (by simp [ray]) (by simp [ray])]
  rw [dg,s.deriv_eq,deriv_const']

theorem m (u w : E) : dg b y u M w=0 := by
  have s : (fun t => b.g (ray y u t) M w) =ᶠ[𝓝 (0:ℝ)] fun _ => v w :=
    (h.reach u).mono fun _ e => e.m _
  rw [dg,s.deriv_eq,deriv_const']

theorem mtz (i : Idx) : dg b y M T (Z i)=c.h (χ y) i := by
  have e : (fun t => b.g (ray y M t) T (Z i)) =ᶠ[𝓝 (0:ℝ)] fun t => (r y+t)*c.h (χ y) i := by
    filter_upwards [h.reach M] with t ht
    rw [ht.tz]; simp [ray]
  rw [dg,e.deriv_eq]
  simp

theorem mtt : dg b y M T T=2*r y * B (χ y) := by
  have e : (fun t => b.g (ray y M t) T T) =ᶠ[𝓝 (0:ℝ)] fun t => (r y+t)^2*B (χ y) := by
    filter_upwards [h.reach M] with t ht
    rw [ht.tt]; simp [ray]
  rw [dg,e.deriv_eq]
  simpa using ((((hasDerivAt_id' (0:ℝ)).const_add (r y)).pow 2).mul_const (B (χ y))).deriv

theorem mzz (i j : Idx) : dg b y M (Z i) (Z j)=0 := by
  have e : (fun t => b.g (ray y M t) (Z i) (Z j)) =ᶠ[𝓝 (0:ℝ)] fun _ => c.g (χ y) i j := by
    filter_upwards [h.reach M] with t ht
    rw [ht.zz]; simp [ray]
  rw [dg,e.deriv_eq,deriv_const']

theorem zzz (i j l : Idx) : dg b y (Z i) (Z j) (Z l) = g1 c (χ y) i j l := by
  apply EventuallyEq.deriv_eq
  filter_upwards [h.reach (Z i)] with t ht
  rw [ht.zz]; simp [ray]
end Neighborhood

#print axioms Neighborhood.sym
#print axioms Neighborhood.time
#print axioms Neighborhood.m
#print axioms Neighborhood.mtz
#print axioms Neighborhood.mtt
#print axioms Neighborhood.mzz
#print axioms Neighborhood.zzz
end PC3461.Null
end
