import PolarRate

/- Integrating the radial part of the horizon one-form gives a
globally positive smooth gauge. The chosen multiplicative constant
sets Γ(0)=1 and leaves the angular generators unchanged. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Polar.Raw.Geometry
variable {k : Raw} (g : k.Geometry) {x t : ℝ}

def potential (x : ℝ) := ∫ y in (0:ℝ)..x, g.normal (k.distance y)
def data : OrbitData :=
  ⟨fun x => Real.exp (-g.potential x),
    k.g11 ∘ k.distance,k.g12 ∘ k.distance,k.g22 ∘ k.distance⟩
def beta (k : Raw) := k.beta ∘ k.distance

theorem potential_cont : ContinuousOn g.potential (Icc 0 k.b) := by
  have h : IntervalIntegrable (g.normal ∘ k.distance) MeasureTheory.volume 0 k.b :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le g.ordered.le]
      exact g.normal_good.volume_cont)
  simpa only [uIcc_of_le g.ordered.le] using!
    intervalIntegral.continuousOn_primitive_interval' h left_mem_uIcc

theorem dpotential (hx : x ∈ Ioo 0 k.b) :
    HasDerivAt g.potential (g.normal (k.distance x)) x := by
  have c := g.normal_good.volume_cont
  have q := c.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have h : IntervalIntegrable (g.normal ∘ k.distance) MeasureTheory.volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact c.mono (Icc_subset_Icc le_rfl hx.2.le)
  exact intervalIntegral.integral_hasDerivAt_right h
    ((c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hx) q

theorem smooth_potential : ContDiffOn ℝ ∞ g.potential (Icc 0 k.b) :=
  of_rate g.ordered g.potential_cont g.normal_good.descend fun _ => g.dpotential

theorem smooth_gamma : ContDiffOn ℝ ∞ g.data.gamma (Icc 0 k.b) :=
  g.smooth_potential.neg.exp

theorem gamma_pos (x : ℝ) : 0<g.data.gamma x := Real.exp_pos _
theorem unit : g.data.gamma 0 = 1 := by simp [data,potential]
theorem radial (hx : x ∈ Ioo 0 k.b) :
    g.data.hRadial x = g.normal (k.distance x) := by
  have e : deriv g.data.gamma x = g.data.gamma x * -g.normal (k.distance x) :=
    (g.dpotential hx).neg.exp.deriv
  rw [OrbitData.hRadial,e]
  field_simp [(g.gamma_pos x).ne']

theorem radial_pull (ht : t ∈ Ioo 0 k.L) :
    g.data.hRadial (k.volume t)*k.density t = k.radial t := by
  have hx : k.volume t ∈ Ioo 0 k.b := by rw [← g.open_image]; exact mem_image_of_mem _ ht
  rw [g.radial hx,g.inverse (Ioo_subset_Icc_self ht),g.normal_at ht,
    div_mul_cancel₀ _ (g.positive_density ht).ne']

include g in
theorem smooth_beta (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => beta k x i) (Icc 0 k.b) := (g.goodB i).descend

theorem pull (ht : t ∈ Icc 0 k.L) :
    g.data.gram (k.volume t) = k.H.gram t ∧
    g.data.determinant (k.volume t) = k.det t ∧ beta k (k.volume t) = k.beta t := by
  change k.H.gram (k.distance (k.volume t)) = _ ∧ k.det (k.distance (k.volume t)) = _ ∧
    k.beta (k.distance (k.volume t)) = _
  simp [g.inverse ht]

theorem determinant : g.data.determinant = k.det ∘ k.distance := rfl
theorem norm (u : Vec) : g.data.axisNormSquared u = k.H.axisNormSquared u ∘ k.distance := rfl

theorem good_norm (u : Vec) : g.Good (k.H.axisNormSquared u) := by
  have m (s) (a : k.Axis s) : EvenRay a.R (k.reflect s (k.H.axisNormSquared u)) := by
    constructor
    · have i := a.h11.smooth
      have j := a.h12.smooth
      have l := a.h22.smooth
      unfold reflect at *
      simp [H,OrbitData.axisNormSquared,Matrix.mulVec_apply_eq_sum,dotProduct,
        Fin.sum_univ_two,OrbitData.gram]
      fun_prop
    intro t _
    simp [reflect]
  refine ⟨?_,m 1 g.left,m (-1) g.right⟩
  have i := g.smooth11
  have j := g.smooth12
  have l := g.smooth22
  change ContDiffOn ℝ ∞ (fun x => k.H.axisNormSquared u x) (Ioo 0 k.L)
  simp [H,OrbitData.axisNormSquared,Matrix.mulVec_apply_eq_sum,dotProduct,
    Fin.sum_univ_two,OrbitData.gram]
  fun_prop

#print axioms smooth_gamma
#print axioms radial_pull
#print axioms smooth_beta
#print axioms pull
#print axioms good_norm
end PC3461.Polar.Raw.Geometry
end
