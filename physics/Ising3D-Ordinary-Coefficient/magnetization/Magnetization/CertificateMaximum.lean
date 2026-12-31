import Ising.Shared.Foundations.Prelude

/-!
# Maximum modulus with an upper bound at the boundary

At the two inner corners of the half-annulus, the argument correction
need not extend continuously. The bound from the interior suffices.
-/

namespace Magnetization.Certificate

open Filter Set Topology

/-- A boundary upper limit of at most one bounds the modulus throughout
a bounded open set. No extension of the function to the frontier is needed. -/
theorem max_of_boundary {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f U)
    (h : ∀ w ∈ frontier U, ∀ ε : ℝ, 1 < ε → ∀ᶠ z in 𝓝[U] w, ‖f z‖ < ε)
    {w : ℂ} (hw : w ∈ U) : ‖f w‖ ≤ 1 := by
  by_contra! hbig
  obtain ⟨t, ht, htw⟩ := exists_between hbig
  let V := U ∩ (fun z ↦ ‖f z‖) ⁻¹' Ioi t
  have hop : IsOpen V := hd.continuousOn.norm.isOpen_inter_preimage ho isOpen_Ioi
  have hsub : V ⊆ U := inter_subset_left
  -- The entire closure of this superlevel set stays away from the boundary.
  have hcl : closure V ⊆ U := by
    intro y hy
    by_contra hyU
    have hyf : y ∈ frontier U :=
      ⟨closure_mono hsub hy, fun hi ↦ hyU (interior_subset hi)⟩
    apply mem_closure_iff_frequently.mp hy
    filter_upwards [eventually_nhdsWithin_iff.mp (h y hyf t ht)] with z hz hzV
    exact (hz hzV.1).not_gt hzV.2
  have htV : ∀ z ∈ frontier V, ‖f z‖ ≤ t := by
    intro z hz
    exact le_of_not_gt fun hz' ↦ hz.2 (hop.interior_eq.symm ▸
      (show z ∈ V from ⟨hcl (frontier_subset_closure hz), hz'⟩))
  exact htw.not_ge (Complex.norm_le_of_forall_mem_frontier_norm_le
    (hb.subset hsub) (hd.mono hcl).diffContOnCl htV (subset_closure ⟨hw, htw⟩))

end Magnetization.Certificate
