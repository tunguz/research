import NullEquations

/- Only the five-dimensional Gaussian null equation is assumed, together with smooth data and Lorentz signature in the specified original charts. -/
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

open LensTorus
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ} {p : H} {f : Domain → Action.T}

structure Vacuum5 (A : MetricAtlas H) (Λ : ℝ) (F : H → ℝ) : Prop where
  smooth : ∀ p, ∀ u ∈ (A.coord p).source, ContDiffAt ℝ ∞ (F ∘ A.coord p) u
  signature : ∀ p, ∀ x ∈ Original.domain A p, Atlas.Lorentz (Original.field A F p x)
  einstein : ∀ p, ∀ x ∈ Original.domain A p,
    Ricci.EinsteinAt Λ (Ricci.asChart (Original.field A F p)) x

def atZero (x : Domain) : E := (0,0,x.2,x.1.1*(2*Real.pi),x.1.2*(2*Real.pi))

theorem coordinates (x : Domain) : χ (atZero x)=x := by
  have nz : 2*Real.pi≠0 := by positivity
  change ((x.1.1*(2*Real.pi)/(2*Real.pi),x.1.2*(2*Real.pi)/(2*Real.pi)),x.2)=x
  rw [mul_div_cancel_right₀ _ nz,mul_div_cancel_right₀ _ nz]

theorem polar_sym {g : E → E → ℝ} (sig : Atlas.Lorentz (g y)) (u w : E) :
    (Ricci.asChart g).g y u w=(Ricci.asChart g).g y w u := by
  rw [Ricci.polarized sig,Ricci.polarized sig,add_comm u w]
  ring

theorem polar_smooth {g : E → E → ℝ}
    (sig : ∀ᶠ z in 𝓝 y, Atlas.Lorentz (g z))
    (c : ∀ u, ContDiffAt ℝ 2 (fun z => g z u) y) :
    Smooth (Ricci.asChart g) y := by
  apply Ricci.smooth_of_components
  intro u w
  apply ((((c (u+w)).sub (c u)).sub (c w)).div_const 2).congr_of_eventuallyEq
  filter_upwards [sig] with z hz using Ricci.polarized (g:=g) hz u w

namespace Vacuum5
variable (a : Vacuum5 A Λ F)
include a

theorem field (hy : y ∈ Original.domain A p) (u : E) :
    ContDiffAt ℝ ∞ (fun w : E × E => Original.field A F p w.1 w.2) (y,u) := by
  have d : ContDiffAt ℝ ∞ (fun w : E × E => Original.rest w.1) (y,u) :=
    Original.rest.contDiff.contDiffAt.comp _ contDiffAt_fst
  have e : ContDiffAt ℝ ∞ (fun w : E × E => Original.rest w.2) (y,u) :=
    Original.rest.contDiff.contDiffAt.comp _ contDiffAt_snd
  have g := (((A.smooth_g p _ hy).comp (f:=fun w : E × E => Original.rest w.1) (y,u) d).clm_apply e).clm_apply e
  have l := ((A.smooth_h p _ hy).comp (f:=fun w : E × E => Original.rest w.1) (y,u) d).clm_apply e
  have j : ContDiffAt ℝ ∞ (fun w : E × E => F (A.coord p (Original.rest w.1))) (y,u) :=
    (a.smooth p _ hy).comp (f:=fun w : E × E => Original.rest w.1) (y,u) d
  unfold Original.field
  exact (((contDiffAt_const.mul (v.contDiff.contDiffAt.comp _ contDiffAt_snd) |>.mul
    (r.contDiff.contDiffAt.comp _ contDiffAt_snd)).add g).add
      (((contDiffAt_const.mul (r.contDiff.contDiffAt.comp _ contDiffAt_fst)).mul
        (v.contDiff.contDiffAt.comp _ contDiffAt_snd)).mul l)).add
    ((((r.contDiff.contDiffAt.comp _ contDiffAt_fst).pow 2).mul
      ((v.contDiff.contDiffAt.comp _ contDiffAt_snd).pow 2)).mul j)

theorem regular (hy : y ∈ Original.domain A p) :
    Smooth (Ricci.asChart (Original.field A F p)) y := by
  apply polar_smooth
  · filter_upwards [(Original.opened A p).eventually_mem hy] with z hz using a.signature p z hz
  intro u
  exact ((a.field hy u).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp _
    (f:=fun z => (z,u)) (contDiffAt_id.prodMk contDiffAt_const)
end Vacuum5

#print axioms coordinates
#print axioms polar_sym
#print axioms polar_smooth
#print axioms Vacuum5.field
#print axioms Vacuum5.regular
end PC3461.Null
end
