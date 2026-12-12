import OriginalEinstein

/- In the input coordinates the stationary field is Killing and satisfies the horizon normal and zero-surface-gravity identities. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2600000
open AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] Ricci.i₁ Ricci.i₁' Ricci.i₂ Ricci.i₂'

variable {p : H} {x : E} {s ψ : ℝ} {f : E → E}
namespace Reduction
variable [ContinuousVAdd Torus H] [T2Space H] (α : Reduction A Λ F)

include α
theorem square (hx : x ∈ domain A p) (u : E) :
    (Ricci.asChart (field A F p)).g x u u = field A F p x u := by
  have t := α.signature hx
  rw [Ricci.polarized t]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := t
  simp only [e,map_add]
  ring

theorem kill (hx : x ∈ domain A p) (u w : E) :
    dg (Ricci.asChart (field A F p)) x T u w = 0 := by
  let b := Ricci.asChart (field A F p)
  have eq : (fun t => b.g (ray x T t) u w) =ᶠ[𝓝 (0:ℝ)] fun _ => b.g x u w := by
    filter_upwards [ray_mem (opened A p) hx T] with t ht
    unfold b
    rw [Ricci.polarized (α.signature ht),Ricci.polarized (α.signature hx)]
    simp [field,ray,show rest T=0 from rfl,show r T=0 from rfl]
  exact eq.deriv_eq.trans (by simp)

theorem zero_derivative (hx : x ∈ domain A p) (hr : r x=0) (u : E) :
    dg (Ricci.asChart (field A F p)) x u T T = 0 := by
  have e : (fun t => (Ricci.asChart (field A F p)).g (ray x u t) T T) =ᶠ[𝓝 (0:ℝ)]
      fun t => r (ray x u t)^2 * F (A.coord p (rest (ray x u t))) := by
    filter_upwards [ray_mem (opened A p) hx u] with t ht
    rw [α.square ht]
    simp [field,show rest T=0 from rfl,show r T=0 from rfl,show v T=1 from rfl]
  have z : rest (ray x u 0) ∈ (A.coord p).source := by rw [ray_zero]; exact hx
  have dh := ((α.equation.chart_smooth p z).differentiableAt (by simp)).comp 0
    (rest.differentiableAt.comp 0 (ray_d x u).differentiableAt)
  rw [dg,e.deriv_eq]
  refine (((proj r (ray_d x u)).pow 2).fun_mul dh.hasDerivAt).deriv.trans ?_
  simp [hr]

theorem horizon (hx : x ∈ domain A p) (hr : r x=0) :
    let b := Ricci.asChart (field A F p)
    (∀ u, b.g x T u = r u) ∧ b.g x T T=0 ∧ Ricci.conn b x T T=0 := by
  let b := Ricci.asChart (field A F p)
  have nz (u : E) : b.g x T u = r u := by
    unfold b
    rw [Ricci.polarized (α.signature hx)]
    simp [field,hr,show rest T=0 from rfl,show r T=0 from rfl,show v T=1 from rfl]
    ring
  refine ⟨nz,by rw [nz]; rfl,?_⟩
  have n := Ricci.polar_invertible (g:=field A F p) (α.signature hx)
  apply n.ext
  intro z
  have e := (Ricci.formula (α.smooth hx) n).koszul T T z
  rw [α.kill hx,α.zero_derivative hx hr] at e
  rw [map_zero,LinearMap.zero_apply]
  linarith
end Reduction

#print axioms Reduction.square
#print axioms Reduction.kill
#print axioms Reduction.zero_derivative
#print axioms Reduction.horizon
end PC3461.Original
end
