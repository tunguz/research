import PerPatchDef
import PerRemoval
import UniqueCFT.Lattice.ExternalField.Separated
import UniqueCFT.Lattice.ExternalField.Partition

/-! Compare the change in log partition function across two finite systems
when the added fields coincide and are supported well inside an ordinary
lattice window. The exterior need not be a lattice graph. -/

noncomputable section
namespace Ising3D.Per

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open UniqueCFT.Mixing UniqueCFT.Overlap IsingI.Harnack

private theorem patch_one_side {V W : Type} [Fintype V] [Fintype W]
    {K : V → V → ℝ} {L : W → W → ℝ}
    {D : Finset Site} {e : ↥D ↪ V} {f : ↥D ↪ W} {x : ↥D} {r R : ℕ}
    (he : WindowEmbedding K e x R) (hf : WindowEmbedding L f x R)
    (g a : V → ℝ) (h d : W → ℝ)
    (gh : ∀ i, g (e i) = h (f i)) (ad : ∀ i, a (e i) = d (f i))
    (ao : ∀ v, v ∉ Set.range e → a v = 0) (do' : ∀ w, w ∉ Set.range f → d w = 0)
    (ai : ∀ i : ↥D, r < latticeRadius (i.val - x.val) → a (e i) = 0)
    (cross : ∀ (S T : Finset ↥D), (∀ i ∈ S, latticeRadius (i.val - x.val) ≤ r) →
      (∀ i ∈ T, R ≤ latticeRadius (i.val - x.val)) → ∀ G : ↥D → ℝ,
      CrossRatioBound (blockWeight (coupling (graph D)) G S T) 2) :
    (Real.log (part K (g + a)) - Real.log (part K g)) -
      (Real.log (part L (h + d)) - Real.log (part L h)) ≤ Real.log 2 := by
  classical
  let P := fun i : ↥D => latticeRadius (i.val - x.val) < R
  let z := fun i => a (e i)
  let u₀ := fun i => g (e i)
  let B := coupling (graph D)
  let S := Finset.univ.filter fun i : ↥D => latticeRadius (i.val - x.val) ≤ r
  let T := Finset.univ.filter fun i : ↥D => R ≤ latticeRadius (i.val - x.val)
  have ineq : part L h * part K (g+a) ≤ 2 * part L (h+d) * part K g := by
    apply part_le_of_induced e he.induced P he.cut g a u₀ z (fun _ _ => rfl) (fun _ => rfl) ao
    intro u hu
    have he' : ∀ i, P i → (h+d) (f i) = (u₀+z) i := by
      intro i _
      exact congrArg₂ (· + ·) (gh i).symm (ad i).symm
    -- Reverse the increment on the second graph to eliminate its exterior too.
    have cmp := part_le_of_induced f hf.induced P hf.cut (h+d) (-d) (u₀+z) (-z)
      he' (fun i => congrArg Neg.neg (ad i).symm)
      (fun w hw => by simp only [Pi.neg_apply, do' w hw, neg_zero])
      (part B (u+z)) (2 * part B u)
    have out : part B (u+z) * part L (h+d + -d) ≤ 2 * part B u * part L (h+d) := by
      apply cmp
      intro v hv
      let w := v + -z - u
      let H := fun t : Bool => if t then z else 0
      let A := fun t : Bool => if t then w else 0
      have hs : ∀ t i, i ∉ S → H t i = 0 := by
        intro t i hi
        have hm : r < latticeRadius (i.val - x.val) := by simpa [S] using hi
        cases t <;> simp [H, z, ai i hm]
      have ht : ∀ t i, i ∉ T → A t i = 0 := by
        intro t i hi
        have hm : P i := by simpa [T, P] using hi
        cases t <;> simp [A, w, hu i hm, hv i hm]
      have cr := (cross S T (fun _ hi => (Finset.mem_filter.mp hi).2)
        (fun _ hi => (Finset.mem_filter.mp hi).2) u).partition H A hs ht true false false true
      have hz : u+z+w = v := by
        unfold w
        rw [add_right_comm, add_sub_cancel, neg_add_cancel_right]
      simp only [H,A, Bool.false_eq_true, ↓reduceIte, add_zero, hz, w, add_sub_cancel] at cr
      dsimp only [B]
      linarith only [cr]
    rw [add_neg_cancel_right] at out
    dsimp only [B] at out
    linarith only [out]
  have hm := Real.log_le_log (mul_pos (part_pos _ _) (part_pos _ _)) ineq
  rw [Real.log_mul (part_pos _ _).ne' (part_pos _ _).ne',
      Real.log_mul (mul_pos (by norm_num : (0:ℝ)<2) (part_pos _ _)).ne' (part_pos _ _).ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (part_pos _ _).ne'] at hm
  linarith only [hm]

/-- Uniform bound for all finite graphs with a common buffered patch. -/
theorem exists_patch_bound (ν : CriticalState) : ∃ b : ℕ, 2 ≤ b ∧ PatchBound b := by
  obtain ⟨b, hb, cross⟩ := exists_exterior_two ν
  refine ⟨b, hb, ?_⟩
  intro V W _ _ K L D e f x r R hr hR he hf g a h d gh ad ao do' ai
  have c := fun (S T : Finset ↥D) hs (ht : ∀ i ∈ T, R ≤ latticeRadius (i.val-x.val)) =>
    cross D x.val r hr S T hs (fun i hi => hR.trans (ht i hi))
  refine abs_sub_le_iff.mpr ⟨patch_one_side he hf g a h d gh ad ao do' ai c, ?_⟩
  exact patch_one_side hf he h d g a (fun i => (gh i).symm) (fun i => (ad i).symm)
    do' ao (fun i hi => (ad i).symm.trans (ai i hi)) c

end Ising3D.Per
end
