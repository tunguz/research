import ActionAxis

/- The inverse function theorem turns independent orbit and normal
directions into a local product chart. No local cross section is
included in the geometric assumptions. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus
variable {H Y B : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup B] [NormedSpace ℝ B]

def patch (a : Normal p) (L : Y →L[ℝ] Plane) (N : B →L[ℝ] T) (w : Y × B) : H :=
  LensLattice.reduce (L w.1) +ᵥ a.chart (N w.2)

structure Transverse (a : Normal p) (L : Y →L[ℝ] Plane) (N : B →L[ℝ] T) : Prop where
  dim : Module.finrank ℝ (Y × B) = Module.finrank ℝ T
  kernel : ∀ y z, velocity a.chart (L y)+N z=0 → y=0 ∧ z=0

namespace Transverse
variable {a : Normal p} {L : Y →L[ℝ] Plane} {N : B →L[ℝ] T}
  [FiniteDimensional ℝ Y] [FiniteDimensional ℝ B]
  (h : Transverse a L N)
include h

theorem inverse : ∃ i : OpenPartialHomeomorph (Y × B) T, 0 ∈ i.source ∧
    ∀ w : Y × B, i w = a.chart.symm (patch a L N w) := by
  let P := L.prodMap N
  let F := joint a.chart ∘ P
  have m : ContDiffAt ℝ 1 (joint a.chart) (P 0) := by
    rw [map_zero]
    exact a.smooth_zero
  have f : ContDiffAt ℝ 1 F 0 := m.comp _ P.contDiff.contDiffAt
  let D := fderiv ℝ F 0
  have d : D = (fderiv ℝ (joint a.chart) 0).comp P := by
    have u := (m.differentiableAt one_ne_zero).hasFDerivAt.comp 0 P.hasFDerivAt
    rw [map_zero] at u
    exact u.fderiv
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro w hw
    rw [d] at hw
    change fderiv ℝ (joint a.chart) 0 (L w.1,N w.2) = 0 at hw
    rw [a.dejoint] at hw
    exact Prod.ext (h.kernel _ _ hw).1 (h.kernel _ _ hw).2
  have surj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) h.dim).mp inj
  let J := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj)
  have i : HasStrictFDerivAt F J.toContinuousLinearMap 0 := f.hasStrictFDerivAt one_ne_zero
  exact ⟨i.toOpenPartialHomeomorph F,i.mem_toOpenPartialHomeomorph_source,fun _ => rfl⟩

theorem box [ContinuousVAdd Torus H] :
    ∃ (U : Set Y) (V : Set B), IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧
      MapsTo N V a.chart.source ∧ InjOn (patch a L N) (U ×ˢ V) ∧
      ∀ W : Set (Y × B), IsOpen W → W ⊆ U ×ˢ V → IsOpen (patch a L N '' W) := by
  obtain ⟨i,hi,eq⟩ := h.inverse
  have c : ContinuousAt (patch a L N) 0 := by
    have x : ContinuousAt a.chart (N (0:B)) := by rw [map_zero]; exact a.chart.continuousAt a.at_zero
    exact (reduce_cont.comp (L.continuous.comp continuous_fst)).continuousAt.vadd
      (x.comp (f:=fun w : Y × B => N w.2) (by fun_prop))
  have e : patch a L N 0=p := by simp [patch,a.center]
  have r : patch a L N 0 ∈ a.chart.target := by rw [e]; exact a.here
  have nh : ∀ᶠ w in 𝓝 ((0:Y),(0:B)), w ∈ i.source ∧ patch a L N w ∈ a.chart.target ∧
      N w.2 ∈ a.chart.source :=
    (i.open_source.eventually_mem hi).and ((c.eventually
      (a.chart.open_target.eventually_mem r)).and
      ((N.continuous.comp continuous_snd).continuousAt.eventually
        (a.chart.open_source.eventually_mem (by simp [a.at_zero]))))
  obtain ⟨U,V,u,u₀,v,v₀,sub⟩ := mem_nhds_prod_iff'.mp nh
  have good (w : Y × B) (hw : w ∈ U ×ˢ V) :
      w ∈ i.source ∧ patch a L N w ∈ a.chart.target ∧ N w.2 ∈ a.chart.source := sub hw
  refine ⟨U,V,u,u₀,v,v₀,fun z hz => (good (0,z) ⟨u₀,hz⟩).2.2,?_,?_⟩
  · intro x hx y hy ex
    apply i.injOn (good x hx).1 (good y hy).1
    rw [eq,eq,ex]
  intro W wo inc
  have op := i.isOpen_image_of_subset_source wo (fun w hw => (good w (inc hw)).1)
  have image : patch a L N '' W = a.chart '' (i '' W) := by
    rw [image_image]
    exact image_congr (fun w hw => by
      rw [eq,a.chart.right_inv (good w (inc hw)).2.1])
  rw [image]
  apply a.chart.isOpen_image_of_subset_source op
  rintro _ ⟨w,hw,rfl⟩
  rw [eq]
  exact a.chart.map_target (good w (inc hw)).2.1

#print axioms inverse
#print axioms box
end Transverse
end PC3461.Action
end
