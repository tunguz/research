import DistanceCoordinates

/- Gaussian null metric in the input angular frame, including the scalar term. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Distance
open Polar PositiveReduction Section

variable {Λ x t : ℝ} {d : OrbitData} {β : ℝ → Vec} {k : Raw}

open Global AdSGeometry

def gaussian (Λ : ℝ) (k : Raw) (z u : W5) :=
  2*v u*r u + (ξ u^2 + LensAxes.pair k.H (ξ z) (angle u) (angle u)) +
    2*r z*v u*(k.radial (ξ z)*ξ u + dotProduct (k.beta (ξ z)) (angle u)) +
    r z^2*v u^2*coefficient Λ k (ξ z)

theorem pull (Λ : ℝ) (g : k.Geometry) {z : W5} (hz : ξ z ∈ Ioo 0 k.L) (u : W5) :
    gaussian Λ k z u = Section.gaussian Λ g.data (Raw.Geometry.beta k)
      (volume k z) (D (volume k) z u) := by
  have h := chart g
  have hn := (g.positive_density hz).ne'
  have hx := Ioo_subset_Icc_self hz
  have tang : angle (D (volume k) z u) = angle u := by
    rw [derivative g hz]
    rfl
  rw [gaussian,Section.gaussian,sectionMetric,sectionForm,tang,
    show ξ (volume k z) = k.volume (ξ z) from rfl,
    show r (volume k z) = r z from rfl,h.coefficient_law hz,h.radial _ hz,h.form _ hx,
    LensAxes.pair,LensAxes.pair,h.gram _ hx,← h.sq_density hz,derivative g hz]
  change _ = 2*v u*r u + ((k.density (ξ z)*ξ u)^2/_+_) +
    2*r z*v u*(g.data.hRadial (k.volume (ξ z))*(k.density (ξ z)*ξ u) + _) + r z^2*v u^2*_
  field_simp

theorem pull_inv (Λ : ℝ) (g : k.Geometry) {z : W5} (hz : ξ z ∈ Ioo 0 k.b) (u : W5) :
    gaussian Λ k (proper k z) (D (proper k) z u) =
      Section.gaussian Λ g.data (Raw.Geometry.beta k) z u := by
  obtain ⟨hp,he,hs⟩ := coordinates g hz
  have eq : volume k ∘ proper k =ᶠ[𝓝 z] id := by
    filter_upwards [ξ.continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hz)] with w hw
    exact (coordinates g (z:=w) hw).2.1
  have h := ((reverse g hp).2.2.differentiableAt (by simp)).hasFDerivAt.comp z
    (hs.differentiableAt (by simp)).hasFDerivAt
  have d := DFunLike.congr_fun (h.unique ((hasFDerivAt_id _).congr_of_eventuallyEq eq)) u
  rw [pull Λ g hp,he]
  have du : D (volume k) (proper k z) (D (proper k) z u) = u := d
  rw [du]

#print axioms pull
#print axioms pull_inv
end PC3461.Distance
end
