import Magnetization.SpinGraph

/-! Restrict a spin configuration independently to a region and its complement. -/

namespace Magnetization.SpinGraph

open Ising3D Finset

variable {V : Type} [DecidableEq V] {A T u v : Finset V}

theorem powerset_split (hT : T ⊆ A) (f : Finset V → ℝ) :
    (∑ s ∈ A.powerset, f s) = ∑ u ∈ T.powerset, ∑ v ∈ (A \ T).powerset, f (u ∪ v) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun s _ => (s ∩ T, s \ T)) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    exact mem_powerset.mpr (union_subset (hp.1.trans hT) (hp.2.trans sdiff_subset))
  · intro s hs
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hs) Subset.rfl)⟩
  · rintro ⟨u, v⟩ hp
    simp only [mem_product, mem_powerset] at hp
    have hu := hp.1
    have hv := hp.2
    apply Prod.ext <;> ext i <;> simp only [mem_union, mem_sdiff, mem_inter] <;>
      have hi : i ∈ v → i ∉ T := fun h => (mem_sdiff.mp (hv h)).2 <;>
      have hj : i ∈ u → i ∈ T := fun h => hu h <;> tauto
  · intro s _
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto

theorem spin_left (_hu : u ⊆ T) (hv : v ⊆ A \ T) {i : V} (hi : i ∈ T) :
    spin (u ∪ v) i = spin u i := by
  have h : i ∉ v := fun h => (mem_sdiff.mp (hv h)).2 hi
  simp [spin, h]

theorem spin_right (hu : u ⊆ T) (_hv : v ⊆ A \ T) {i : V} (hi : i ∈ A \ T) :
    spin (u ∪ v) i = spin v i := by
  have h : i ∉ u := fun h => (mem_sdiff.mp hi).2 (hu h)
  simp [spin, h]

end Magnetization.SpinGraph
