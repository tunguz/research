import CreatedNatural

/- The intrinsic equation for (γ,h) alone. No scalar, coordinate gauge,
or symmetry of a scalar is part of this hypothesis. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action Geodesic LensTorus Section
attribute [local instance] iD iD' iM iM' iT iT'

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {A : MetricAtlas H} {a : H} {f : Domain → T} {x : Domain} {Λ : ℝ}

def HorizonEquation (A : MetricAtlas H) (Λ : ℝ) :=
  ∀ (p : H) (u : Domain) (f : Domain → T), f u ∈ (A.coord p).source →
    ContDiffAt ℝ ∞ f u → Function.Bijective (fderiv ℝ f u) →
      (pull (A.g p) (A.h p) f).Equation Λ u

def standard : Domain ≃L[ℝ] T := ContinuousLinearEquiv.ofFinrankEq (by
  simp [Domain,Plane,T,Module.finrank_prod,Complex.finrank_real_complex])

theorem standard_rank : Function.Bijective (fderiv ℝ standard 0) := by
  rw [standard.hasFDerivAt.fderiv]
  exact standard.bijective

def scalar (A : MetricAtlas H) (Λ : ℝ) (p : H) :=
  (pull (A.g p) (A.h p) standard).coefficient Λ 0

theorem scalar_formula (u : f x ∈ (A.coord a).source) (h : ContDiffAt ℝ ∞ f x)
    (rank : Function.Bijective (fderiv ℝ f x)) (Λ : ℝ) :
    scalar A Λ (A.coord a (f x)) = (pull (A.g a) (A.h a) f).coefficient Λ x := by
  let r := A.coord a (f x)
  let t := transition (A.coord a) (A.coord r) 0
  have l : A.coord a (f x) ∈ (A.coord r).target := by
    simpa only [A.point] using (A.coord r).map_source (A.at_zero r)
  have b : (A.coord r).symm r=0 := by
    simpa only [A.point] using (A.coord r).left_inv (A.at_zero r)
  have e : (t ∘ f) x=standard 0 := by
    simp only [t,transition,Function.comp_apply,zero_vadd,map_zero]
    exact b
  have j := Original.change u l
  have d : Function.Bijective (fderiv ℝ (t ∘ f) x) := by
    rw [fderiv_comp _ (j.1.differentiableAt (by simp)) (h.differentiableAt (by simp))]
    exact j.2.1.comp rank
  let c := pull (A.g r) (A.h r) (t ∘ f)
  let c' := pull (A.g a) (A.h a) f
  have k : ∀ᶠ y in 𝓝 x, c.g y=c'.g y ∧ c.h y=c'.h y := by
    have ct := ((A.coord a).continuousAt u).comp h.continuousAt
    filter_upwards [h.continuousAt.eventually ((A.coord a).open_source.eventually_mem u),
      ct.eventually ((A.coord r).open_target.eventually_mem l),
      (h.of_le (m:=1) (by simp)).eventually (by simp)] with y uy ly hy
    have o := Original.change uy ly
    have z : fderiv ℝ (t ∘ f) y = (fderiv ℝ t (f y)).comp (fderiv ℝ f y) :=
      fderiv_comp y (o.1.differentiableAt (by simp)) (hy.differentiableAt one_ne_zero)
    constructor
    · ext i m
      simp only [c,c',pull,Matrix.of_apply,Function.comp_apply,z,ContinuousLinearMap.comp_apply]
      exact o.2.2.1 _ _
    funext i
    simp only [c,c',pull,Function.comp_apply,z,ContinuousLinearMap.comp_apply]
    exact o.2.2.2 _
  have l₀ : standard 0 ∈ (A.coord r).source := by rw [map_zero]; exact A.at_zero r
  exact (Scalar.same_chart l₀ standard.contDiff.contDiffAt standard_rank (j.1.comp x h)
    d e.symm Λ).trans (Components.coefficient_congr (c:=c) (d:=c')
    (k.mono fun _ d => d.1) (k.mono fun _ d => d.2) Λ)

theorem HorizonEquation.vacuum (h : HorizonEquation A Λ) :
    Vacuum A Λ (scalar A Λ) :=
  fun p x f u b r => ⟨h p x f u b r,scalar_formula u b r Λ⟩

theorem Vacuum.unique {F : H → ℝ} (h : Vacuum A Λ F) : F=scalar A Λ := by
  funext p
  have z : standard 0 ∈ (A.coord p).source := by rw [map_zero]; exact A.at_zero p
  have e := (h p 0 standard z standard.contDiff.contDiffAt standard_rank).2
  rw [map_zero,A.point] at e
  exact e

theorem HorizonEquation.potential (h : HorizonEquation A Λ) :
    ∃! F : H → ℝ, Vacuum A Λ F := ⟨_,h.vacuum,fun _ d => d.unique⟩

theorem vacuum_iff {F : H → ℝ} :
    Vacuum A Λ F ↔ HorizonEquation A Λ ∧ F=scalar A Λ := by
  constructor
  · intro h
    exact ⟨fun p x f u b r => (h p x f u b r).1,h.unique⟩
  rintro ⟨h,rfl⟩
  exact h.vacuum

#print axioms scalar_formula
#print axioms HorizonEquation.vacuum
#print axioms HorizonEquation.potential
#print axioms vacuum_iff
end PC3461.Intrinsic
end
