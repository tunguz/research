import CreatedJet
import NormalPullback

/- Metric contraction removes the inverse metric in the Christoffel
symbols. This exposes the cancellation of coordinate acceleration. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Intrinsic.Scalar
open PC3461.Field PC3461.Action Geodesic LensTorus Section
attribute [local instance] iD iD' iM iM' iT iT'

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {A : MetricAtlas H} {a : H} {f : Domain → T} {x : Domain}

def correct (c : Components) (x : Domain) (W : Idx → T) (i j : Idx) :=
  ∑ m, c.Γ x m i j • W m

theorem correct_pair (u : f x ∈ (A.coord a).source) (h : ContDiffAt ℝ ∞ f x)
    (rank : Function.Bijective (fderiv ℝ f x)) (i j : Idx) (z : T) :
    A.g a (f x) z (correct (pull (A.g a) (A.h a) f) x (frame f x) i j) =
      lower (fderiv ℝ (A.g a) (f x)) (frame f x i) (frame f x j) z +
      A.g a (f x) z (acc f x i j) := by
  let c := pull (A.g a) (A.h a) f
  have b (l : Idx) :
      A.g a (f x) (frame f x l) (correct c x (frame f x) i j) =
      lower (fderiv ℝ (A.g a) (f x)) (frame f x i) (frame f x j) (frame f x l) +
      A.g a (f x) (frame f x l) (acc f x i j) := by
    rw [← law u h, ← Null.lower (invertible u rank)]
    simp only [correct,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro m _
    exact mul_comm _ _
  unfold c at b
  obtain ⟨v,e⟩ := expansion rank z
  rw [← e]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,b,mul_add,Finset.sum_add_distrib]

def form (g : T → MetricForm) (b : T → Geodesic.Dual) (y : T) : T →ₗ[ℝ] T →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun u v => b y u * b y v - fderiv ℝ b y u v +
    lower (fderiv ℝ g y) u v ((g y).inverse (b y))) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [lower_eval,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring

theorem form_eval (g : T → MetricForm) (b : T → Geodesic.Dual) (y u v : T) :
    form g b y u v = b y u * b y v - fderiv ℝ b y u v +
      lower (fderiv ℝ g y) u v ((g y).inverse (b y)) := rfl

theorem components (u : f x ∈ (A.coord a).source) (h : ContDiffAt ℝ ∞ f x)
    (rank : Function.Bijective (fderiv ℝ f x)) (i j : Idx) :
    let c := pull (A.g a) (A.h a) f
    c.h x i * c.h x j - c.cov x i j =
      form (A.g a) (A.h a) (f x) (frame f x i) (frame f x j) := by
  intro c
  let X := (A.g a (f x)).inverse (A.h a (f x))
  have d : A.g a (f x) X=A.h a (f x) :=
    (ContinuousLinearMap.IsInvertible.inverse_apply_eq ((A.localMetric a).invertible u) |>.mp rfl).symm
  have b := correct_pair u h rank i j X
  simp only [d,correct,map_sum,map_smul,smul_eq_mul] at b
  rw [Components.cov,dh u h,form_eval]
  change A.h a (f x) (frame f x i) * A.h a (f x) (frame f x j) -
    (_ - ∑ m, c.Γ x m i j * A.h a (f x) (frame f x m)) = _
  rw [b]
  ring

#print axioms components
end PC3461.Intrinsic.Scalar
end
