import CreatedContraction

/- The Gaussian null coefficient is independent of the coordinate
parametrization even for a change with nonzero second derivative. -/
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

theorem contract (u : f x ∈ (A.coord a).source) (h : ContDiffAt ℝ ∞ f x)
    (rank : Function.Bijective (fderiv ℝ f x)) (Λ : ℝ) :
    let c := pull (A.g a) (A.h a) f
    c.coefficient Λ x = (∑ i, form (A.g a) (A.h a) (f x) (frame f x i)
      (coframe c x (frame f x) i))/2 + Λ := by
  simp only [Components.coefficient,components u h rank,coframe,map_sum,map_smul,smul_eq_mul]

theorem same_chart {f' : Domain → T} {x' : Domain}
    (u : f x ∈ (A.coord a).source) (h : ContDiffAt ℝ ∞ f x)
    (rank : Function.Bijective (fderiv ℝ f x)) (h' : ContDiffAt ℝ ∞ f' x')
    (rank' : Function.Bijective (fderiv ℝ f' x')) (e : f x=f' x') (Λ : ℝ) :
    (pull (A.g a) (A.h a) f).coefficient Λ x =
    (pull (A.g a) (A.h a) f').coefficient Λ x' := by
  have u' : f' x' ∈ (A.coord a).source := e ▸ u
  have d := reciprocal u rank
  rw [e] at d
  rw [contract u h rank,contract u' h' rank',e]
  exact congrArg (fun z => z/2+Λ) (change ((A.localMetric a).invertible u') d
    (reciprocal u' rank') (form (A.g a) (A.h a) (f' x')))

#print axioms same_chart
end PC3461.Intrinsic.Scalar
end
