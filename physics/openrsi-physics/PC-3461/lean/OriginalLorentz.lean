import OriginalExistence
import RicciCovariance

/- Lorentz signature and smooth coefficients in the original five-dimensional Gaussian null charts. -/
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

theorem component (h : Intrinsic.Vacuum A Λ F) (hx : x ∈ domain A p) (u : E) :
    ContDiffAt ℝ ∞ (fun y => field A F p y u) x := by
  have g : ContDiffAt ℝ ∞ (fun y => A.g p (rest y) (rest u) (rest u)) x :=
    (((A.smooth_g p _ hx).comp x rest.contDiff.contDiffAt).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const
  have l : ContDiffAt ℝ ∞ (fun y => A.h p (rest y) (rest u)) x :=
    ((A.smooth_h p _ hx).comp x rest.contDiff.contDiffAt).clm_apply contDiffAt_const
  have c : ContDiffAt ℝ ∞ (fun y => F (A.coord p (rest y))) x :=
    (h.chart_smooth p hx).comp x rest.contDiff.contDiffAt
  unfold field
  exact ((contDiffAt_const.add g).add ((contDiffAt_const.mul r.contDiff.contDiffAt
    |>.mul contDiffAt_const).mul l)).add
    (((r.contDiff.contDiffAt.pow 2).mul contDiffAt_const).mul c)

theorem lorentz_scale {g : E → ℝ} {t : ℝ} (q : Atlas.Lorentz g) (p : 0<t) :
    Atlas.Lorentz (fun u => t*g u) := by
  obtain ⟨A,B,C,D,F,a,b,c,d,h,e⟩ := q
  refine ⟨t*A,t*B,t*C,t*D,F,mul_pos p a,mul_pos p b,mul_pos p c,mul_pos p d,h,fun z => ?_⟩
  dsimp only
  rw [e]
  ring

namespace Reduction
variable [ContinuousVAdd Torus H] [T2Space H] (α : Reduction A Λ F)

omit [ContinuousVAdd Torus H] [T2Space H] in
theorem disk_lift (hx : x ∈ domain A p) :
    ∃ (s ψ : ℝ) (f : E → E), s^2=1 ∧ f x ∈ Atlas.dom ∧ ContinuousAt f x ∧
      Represents α.model A p s ψ f x := by
  obtain ⟨s,ψ,hs,y,hy,e⟩ := Atlas.surj (α.map (project A p x))
  let q := disk α.label s ψ (Atlas.resolve α.complete.2.1 hs)
  obtain ⟨f,cf,ef,h⟩ := lift (P:=input A F p) (Q:=q) (φ:=α.map) (y:=y) hx hy e
  exact ⟨s,ψ,f,hs,ef.symm ▸ hy,cf,h⟩

include α
theorem signature (hx : x ∈ domain A p) : Atlas.Lorentz (field A F p x) := by
  obtain ⟨s,ψ,f,hs,hf,cf,h⟩ := α.disk_lift hx
  let D := Atlas.resolve α.complete.2.1 hs
  have m := h.pull α.normal α.model.sphere α.equation α.potential D hs hx hf cf
  have b := rank hx F (f:=Jac f x) (b:=D.field (f x)) α.ne m
  have t := lorentz_scale ((D.signature α.complete.1 α.complete.2.1 hs hf).pull
    (Jac f x).toLinearMap b) (inv_pos.mpr (neg_pos.mpr α.model.p.neg))
  have j : (fun z => (-Λ)⁻¹*D.field (f x) (Jac f x z)) = field A F p x := by
    funext u
    rw [m,inv_mul_cancel_left₀ α.ne]
  exact j ▸ t

theorem smooth (hx : x ∈ domain A p) : Smooth (Ricci.asChart (field A F p)) x := by
  apply Ricci.smooth_of_components
  intro u w
  have c (z : E) := (component α.equation hx z).of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)
  apply ((((c (u+w)).sub (c u)).sub (c w)).div_const 2).congr_of_eventuallyEq
  filter_upwards [(opened A p).eventually_mem hx] with y hy
  exact Ricci.polarized (g:=field A F p) (α.signature hy) u w
end Reduction

#print axioms component
#print axioms lorentz_scale
#print axioms Reduction.disk_lift
#print axioms Reduction.signature
#print axioms Reduction.smooth
end PC3461.Original
end
