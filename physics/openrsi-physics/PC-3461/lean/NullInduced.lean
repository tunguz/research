import NullTensor

/- Every spatial test chart extends to a spacetime chart. Tensor covariance and the calculation at radius zero give the intrinsic equation in that chart. -/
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

namespace Vacuum5
variable (a : Vacuum5 A Λ F)
include a

theorem evaluated_smooth (t : Test A p f y) :
    Smooth (Ricci.asChart (evaluated A F p f)) y := by
  apply polar_smooth
  · filter_upwards [t.near] with z hz
    exact (a.signature _ _ hz.1).pull (D (Original.sweep f) z).toLinearMap hz.2.1
  intro u
  have c : ContDiffAt ℝ ∞ (fun z => D (Original.sweep f) z u) y :=
    (t.extended.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact ((a.field t.source _).comp (f:=fun z => (Original.sweep f z,D (Original.sweep f) z u))
    y (t.extended.prodMk c)).of_le (by simp)

theorem pulls (t : Test A p f y) :
    Ricci.Pull (Ricci.asChart (evaluated A F p f)) (Ricci.asChart (Original.field A F p))
      (Original.sweep f) y := by
  refine ⟨t.extended.of_le (by simp),t.rank,?_⟩
  filter_upwards [t.near] with z hz
  exact compare (a.signature _ _ hz.1) hz.2.1

theorem restrict (t : Test A p f y) (z : r y=0) :
    (Intrinsic.pull (A.g p) (A.h p) f).Equation Λ (χ y) ∧
    F (A.coord p (f (χ y))) = (Intrinsic.pull (A.g p) (A.h p) f).coefficient Λ (χ y) := by
  have s := a.evaluated_smooth t
  have n : Ricci.Nonsingular (Ricci.asChart (evaluated A F p f)) y :=
    Ricci.polar_invertible ((a.signature p _ t.source).pull
      (D (Original.sweep f) y).toLinearMap t.rank)
  have h : Frame (Ricci.asChart (evaluated A F p f)) (Intrinsic.pull (A.g p) (A.h p) f)
      (F ∘ A.coord p ∘ f) y := by
    refine ⟨z,t.spatial,s,n,?_⟩
    filter_upwards [t.near] with _ e using entries a e.1 e.2.1 e.2.2
  apply h.induced
  refine (a.pulls t).covariance s n (a.regular t.source)
    (Ricci.polar_invertible (a.signature _ _ t.source)) ?_ (a.einstein _ _ t.source)
  filter_upwards [(Original.opened A p).eventually_mem t.source]
    with y hy using polar_sym (a.signature p y hy)

theorem vacuum : Intrinsic.Vacuum A Λ F := by
  intro p x f i s k
  have t : Test A p f (atZero x) := by
    constructor <;> rw [coordinates] <;> assumption
  simpa only [coordinates] using a.restrict t (show r (atZero x)=0 from rfl)
end Vacuum5

#print axioms Vacuum5.evaluated_smooth
#print axioms Vacuum5.pulls
#print axioms Vacuum5.restrict
#print axioms Vacuum5.vacuum
end PC3461.Null
end
