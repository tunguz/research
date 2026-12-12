import DistanceSystem
import SectionPullback

/- Smooth inverse radial changes between the two regular Gaussian charts. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Distance
open Polar PositiveReduction Section

variable {Λ x t : ℝ} {d : OrbitData} {β : ℝ → Vec} {k : Raw}

open Global AdSGeometry

def proper (k : Raw) (z : W5) : W5 := (v z,r z,k.distance (ξ z),θ z,η z)
def volume (k : Raw) (z : W5) : W5 := (v z,r z,k.volume (ξ z),θ z,η z)

variable (g : k.Geometry)
include g

theorem smooth_volume : ContDiffOn ℝ ∞ k.volume (Ioo 0 k.L) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun t ht => (g.dvolume ht).differentiableAt.differentiableWithinAt,
    g.density_smooth.congr (fun t ht => (g.dvolume ht).deriv)⟩

theorem smooth_distance : ContDiffOn ℝ ∞ k.distance (Ioo 0 k.b) := by
  have hp := g.regular.angular_positive
  have hd := ((smoothD g.regular).mono Ioo_subset_Icc_self).sqrt (fun y hy => (hp y hy).2.ne')
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht => (g.ddistance ht).differentiableAt.differentiableWithinAt,
    (hd.inv (fun y hy => (Real.sqrt_pos.mpr (hp y hy).2).ne')).congr ?_⟩
  intro y hy
  have e := (g.pull (Ioo_subset_Icc_self (g.inside hy))).2.1
  rw [(g.covers (Ioo_subset_Icc_self hy)).2] at e
  simp only [(g.ddistance hy).deriv,Pi.inv_apply,e,Raw.density]

variable {z : W5}

theorem coordinates (hz : ξ z ∈ Ioo 0 k.b) :
    ξ (proper k z) ∈ Ioo 0 k.L ∧ volume k (proper k z) = z ∧
      ContDiffAt ℝ ∞ (proper k) z := by
  have h : ContDiffAt ℝ ∞ (fun y => k.distance (ξ y)) z :=
    ((smooth_distance g).contDiffAt (isOpen_Ioo.mem_nhds hz)).comp z ξ.contDiff.contDiffAt
  refine ⟨g.inside hz,?_,v.contDiff.contDiffAt.prodMk (r.contDiff.contDiffAt.prodMk
    (h.prodMk (θ.contDiff.contDiffAt.prodMk η.contDiff.contDiffAt)))⟩
  change (v z,r z,k.volume (k.distance (ξ z)),θ z,η z) = z
  rw [(g.covers (Ioo_subset_Icc_self hz)).2]
  rfl

theorem reverse (hz : ξ z ∈ Ioo 0 k.L) :
    ξ (volume k z) ∈ Ioo 0 k.b ∧ proper k (volume k z) = z ∧
      ContDiffAt ℝ ∞ (volume k) z := by
  have h : ContDiffAt ℝ ∞ (fun y => k.volume (ξ y)) z :=
    ((smooth_volume g).contDiffAt (isOpen_Ioo.mem_nhds hz)).comp z ξ.contDiff.contDiffAt
  refine ⟨(chart g).inside hz,?_,v.contDiff.contDiffAt.prodMk (r.contDiff.contDiffAt.prodMk
    (h.prodMk (θ.contDiff.contDiffAt.prodMk η.contDiff.contDiffAt)))⟩
  change (v z,r z,k.distance (k.volume (ξ z)),θ z,η z) = z
  rw [g.inverse (Ioo_subset_Icc_self hz)]
  rfl

theorem derivative (hz : ξ z ∈ Ioo 0 k.L) (u : W5) :
    D (volume k) z u = (v u,r u,k.density (ξ z) * ξ u,θ u,η u) := by
  have h := v.hasFDerivAt.prodMk (r.hasFDerivAt.prodMk
    (((g.dvolume hz).comp_hasFDerivAt z ξ.hasFDerivAt).prodMk (θ.hasFDerivAt.prodMk η.hasFDerivAt)))
  simp only [Function.comp_apply] at h
  unfold D volume
  rw [h.fderiv]
  rfl

#print axioms smooth_volume
#print axioms smooth_distance
#print axioms coordinates
#print axioms reverse
#print axioms derivative
end PC3461.Distance
end
