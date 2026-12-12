import NullFirst

/- Second derivatives at the horizon. The potential and spatial derivatives of the horizon one-form enter through different components. -/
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

theorem here : Entries b c B y := h.near.self_of_nhds
theorem hood : Neighborhood b c B y := h.near

theorem tt : b.g y T T=0 := by rw [h.here.tt,h.zero]; ring
theorem tz (i : Idx) : b.g y T (Z i)=0 := by rw [h.here.tz,h.zero,zero_mul]

theorem ztt (i : Idx) : dg b y (Z i) T T=0 := by
  have e : (fun t => b.g (ray y (Z i) t) T T) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [h.hood.reach (Z i)] with t ht
    rw [ht.tt]
    simp [ray,h.zero]
  rw [dg,e.deriv_eq,deriv_const']

theorem ztz (i j : Idx) : dg b y (Z i) T (Z j)=0 := by
  have e : (fun t => b.g (ray y (Z i) t) T (Z j)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [h.hood.reach (Z i)] with t ht
    rw [ht.tz]
    simp [ray,h.zero]
  rw [dg,e.deriv_eq,deriv_const']

theorem sym (u w i j : E) : ddg b y u w i j=ddg b y u w j i := by
  obtain ⟨s,m,op,i'⟩ := mem_nhds_iff.mp h.near
  exact sym_dd op i' (fun _ hy => (m hy).sym) _ _ _ _

theorem next (u : E) : ∀ᶠ t in 𝓝 (0:ℝ), Neighborhood b c B (ray y u t) := by
  have d : Tendsto (ray y u) (𝓝 0) (𝓝 y) := by simpa using (ray_d y u).continuousAt.tendsto
  exact d.eventually h.near.eventually_nhds

theorem dT (u i j : E) : ddg b y u T i j=0 := by
  have e : (fun t => dg b (ray y u t) T i j) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 :=
    (h.next u).mono (fun _ l => l.time _ _)
  rw [ddg,e.deriv_eq,deriv_const']

theorem dM (u w i : E) : ddg b y u w M i=0 := by
  have e : (fun t => dg b (ray y u t) w M i) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 :=
    (h.next u).mono (fun _ l => l.m _ _)
  rw [ddg,e.deriv_eq,deriv_const']

theorem mmtt : ddg b y M M T T=2*B (χ y) := by
  have e : (fun t => dg b (ray y M t) M T T) =ᶠ[𝓝 (0:ℝ)] fun t => 2*t*B (χ y) := by
    filter_upwards [h.next M] with t ht
    rw [ht.mtt]
    simp [ray,h.zero]
  rw [ddg,e.deriv_eq]
  simp

theorem zmtz (i j : Idx) :
    ddg b y (Z i) M T (Z j)=diff i (fun x => c.h x j) (χ y) := by
  apply EventuallyEq.deriv_eq
  filter_upwards [h.next (Z i)] with t ht
  rw [ht.mtz]
  simp [ray]

theorem spatial2 (i j k l : Idx) :
    ddg b y (Z i) (Z j) (Z k) (Z l)=g2 c (χ y) i j k l := by
  apply EventuallyEq.deriv_eq
  filter_upwards [h.next (Z i)] with t ht
  rw [ht.zzz]
  simp [ray]

end Frame

#print axioms Frame.ztt
#print axioms Frame.ztz
#print axioms Frame.sym
#print axioms Frame.dT
#print axioms Frame.dM
#print axioms Frame.mmtt
#print axioms Frame.zmtz
#print axioms Frame.spatial2
end PC3461.Null
end
