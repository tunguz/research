import NullAmbient

/- Extend any smooth regular spatial chart by the two unchanged null coordinates. The extended Jacobian is invertible in a neighborhood. -/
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

structure Test (A : MetricAtlas H) (p : H) (f : Domain → Action.T) (y : E) : Prop where
  inside : f (χ y) ∈ (A.coord p).source
  smooth : ContDiffAt ℝ ∞ f (χ y)
  bij : Function.Bijective (fderiv ℝ f (χ y))

theorem sweep_D (d : DifferentiableAt ℝ f (χ y)) (u : E) :
    D (Original.sweep f) y u =
      Original.flatten (v u,r u,fderiv ℝ f (χ y) (χ u)) :=
  DFunLike.congr_fun (Original.flatten.hasFDerivAt.comp y (v.hasFDerivAt.prodMk
    (r.hasFDerivAt.prodMk (d.hasFDerivAt.comp y Original.args.hasFDerivAt)))).fderiv u

namespace Test
variable (t : Test A p f y)
include t

theorem spatial : Regular (Intrinsic.pull (A.g p) (A.h p) f) (χ y) := by
  refine ⟨?_,?_,?_,Intrinsic.invertible t.inside t.bij⟩
  · filter_upwards [t.smooth.continuousAt.eventually
      ((A.coord p).open_source.eventually_mem t.inside)] with z hz
    exact fun _ _ => A.sym p _ hz _ _
  · intro i j
    have c := t.smooth.fderiv_right (m:=∞) (by simp)
    exact (((A.smooth_g p _ t.inside).comp _ t.smooth).clm_apply
      (c.clm_apply contDiffAt_const)).clm_apply (c.clm_apply contDiffAt_const)
  intro i
  exact ((A.smooth_h p _ t.inside).comp _ t.smooth).clm_apply
    ((t.smooth.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)

theorem source : Original.sweep f y ∈ Original.domain A p := t.inside

theorem extended : ContDiffAt ℝ ∞ (Original.sweep f) y :=
  Original.flatten.contDiff.contDiffAt.comp y (v.contDiff.contDiffAt.prodMk
    (r.contDiff.contDiffAt.prodMk (t.smooth.comp y Original.args.contDiff.contDiffAt)))

theorem rank : Function.Bijective (D (Original.sweep f) y) := by
  have h : Function.Injective (D (Original.sweep f) y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u m
    rw [sweep_D (t.smooth.differentiableAt (by simp)),← map_zero Original.flatten] at m
    obtain ⟨i,j,l⟩ : v u=0 ∧ r u=0 ∧ fderiv ℝ f (χ y) (χ u)=0 :=
      ⟨congrArg Prod.fst (Original.flatten.injective m),
        congrArg (fun z => z.2.1) (Original.flatten.injective m),
        congrArg (fun z => z.2.2) (Original.flatten.injective m)⟩
    have e := t.bij.1 (l.trans (map_zero _).symm)
    change ((θ u/(2*Real.pi),η u/(2*Real.pi)),ξ u)=(0:Domain) at e
    have nz : 2*Real.pi≠0 := by positivity
    simp [div_eq_zero_iff,nz] at e
    apply Global.coords <;> simp [i,j,e]
  exact ⟨h,LinearMap.surjective_of_injective (f:=(D (Original.sweep f) y).toLinearMap) h⟩

theorem near :
    ∀ᶠ z in 𝓝 y, Original.sweep f z ∈ Original.domain A p ∧
      Function.Bijective (D (Original.sweep f) z) ∧ DifferentiableAt ℝ f (χ z) := by
  have d := t.extended.continuousAt_fderiv (by simp)
  have e : (D (Original.sweep f) y).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective (D (Original.sweep f) y)
      (LinearMap.ker_eq_bot.mpr t.rank.1) (LinearMap.range_eq_top.mpr t.rank.2),rfl⟩
  filter_upwards [d.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem e),
    t.extended.continuousAt.eventually ((Original.opened A p).eventually_mem t.source),
    Original.args.continuous.continuousAt.eventually
      ((t.smooth.of_le (m:=1) (by simp)).eventually (by simp))] with z hz iz dz
  obtain ⟨a,j⟩ := hz
  exact ⟨iz,by unfold AdSGeometry.D; rw [← j]; exact a.bijective,dz.differentiableAt one_ne_zero⟩
end Test

#print axioms sweep_D
#print axioms Test.spatial
#print axioms Test.extended
#print axioms Test.rank
#print axioms Test.near
end PC3461.Null
end
