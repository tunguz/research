import RVBase
import UniqueCFT.Lattice.Overlap.Truncation
import IsingI.Shell.Monotone

/-! A uniform pointwise error for replacing the homogeneous field by a
compact source. The proof uses the CLMX bound with a larger free domain
that contains an arbitrary translated cube about the observation site. -/

namespace Ising3D

open ConstructiveQFT.Model.Ising3D.ScalingLimit IsingI IsingI.Magnetic

/-- The approximation is uniform in the field outside the inner window. -/
theorem rv_point (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : ↥(box N)) (r : ℕ), 0 < r →
      (∀ y : Site, latticeRadius (y - x.val) ≤ r → y ∈ box N) →
      ∀ (h : ℝ), 0 ≤ h → ∀ g : ↥(box N) → ℝ,
      (∀ y : ↥(box N), latticeRadius (y.val - x.val) < r → g y = h) →
      |DSS.mean (Wall.J (box N)) g x - homogeneous h| ≤
        C * Real.sqrt (axialCorrelation ν r) := by
  obtain ⟨D,hD,bound⟩ := UniqueCFT.Overlap.truncation_error ν
  refine ⟨Real.sqrt D, Real.sqrt_pos.mpr hD, ?_⟩
  intro N x r hr hx h hh g hg
  let M := DSS.mean (Wall.J (box N)) g x
  let E := Real.sqrt D * Real.sqrt (axialCorrelation ν r)
  have aux (k : ℕ) : ∃ m : ℝ, center h k ≤ m ∧ m ≤ homogeneous h ∧ |m - M| ≤ E := by
    let U := box N ∪ (box k).image (fun y => y + x.val)
    have hNU : box N ⊆ U := Finset.subset_union_left
    have hk : ∀ y ∈ box k, y + x.val ∈ U := fun y hy =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    let y := BoxHit.gridInclusion hNU x
    refine ⟨DSS.mean (Wall.J U) (fun _ => h) y, ?_, finite_le_homogeneous hh U y, ?_⟩
    · let z : ↥(box k) := ⟨0, by simp [box, Fintype.mem_piFinset]⟩
      have he : (⟨z.val + x.val, hk _ z.property⟩ : ↥U) = y := Subtype.ext (zero_add _)
      rw [← he]
      exact Wall.translate_mean_le x.val hk (fun _ => hh) (fun _ => hh) (fun _ => le_rfl) z
    · have H := bound (r : ℝ) (by exact_mod_cast hr) hNU x
      rw [Nat.floor_natCast] at H
      have B := H (fun z hz => hx z.val hz) (fun _ => h) g
        (fun z hz => (hg z hz).symm)
      rw [Shell.coupling_eq, Shell.coupling_eq] at B
      have hB := Real.sqrt_le_sqrt B
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hD.le] at hB
      exact hB
  change |M - homogeneous h| ≤ E
  rw [abs_le]
  constructor
  · have huv : homogeneous h ≤ E + M := by
      apply ciSup_le
      intro k
      obtain ⟨m,hk,_,hm⟩ := aux k
      exact hk.trans (sub_le_iff_le_add.mp (abs_le.mp hm).2)
    linarith only [huv]
  · obtain ⟨m,_,hle,hm⟩ := aux 0
    linarith only [hle,(abs_le.mp hm).1]

end Ising3D

#print axioms Ising3D.rv_point
