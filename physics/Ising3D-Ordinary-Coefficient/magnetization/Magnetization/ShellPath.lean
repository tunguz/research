import Magnetization.TorusEdges
import Magnetization.SpinGraph
import Magnetization.Cube

/-!
# A shell test for every connected support

If a connected torus cluster reaches outside an embedded cube, the cuts
at all the intermediate radii must be crossed. A lift of each crossing
gives the lattice sites used by the variance estimate.
-/

namespace Magnetization

open Ising3D SpinGraph Finset

private theorem shell_distance {r : ℕ} {x : Fin 3 → ℤ}
    (hx : x ∈ Magnetization.cube (r+1)) (hn : x ∉ Magnetization.cube r) :
    dist x 0 = ((r+1 : ℕ) : ℝ) := by
  rw [dist_zero_right]
  refine le_antisymm (cube_mem_norm.mp hx) ?_
  rw [cube_mem] at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  apply le_trans _ (norm_le_pi_norm x i)
  rw [Int.norm_eq_abs]
  have hpos := le_abs_self (x i)
  have hneg := neg_le_abs (x i)
  exact_mod_cast (show ((r+1 : ℕ) : ℤ) ≤ |x i| by omega)

private theorem shell_neighbour {L r : ℕ} {x : Fin 3 → ℤ}
    (hx : x ∈ Magnetization.cube r) (i : Fin 3) :
    infraEmbed L x + infraUnit L i ∈ (Magnetization.cube (r+1)).image (infraEmbed L) ∧
    infraEmbed L x - infraUnit L i ∈ (Magnetization.cube (r+1)).image (infraEmbed L) := by
  let e : Fin 3 → ℤ := Pi.single i 1
  constructor
  · refine mem_image.mpr ⟨x + e, cube_mem.mpr ?_, ?_⟩
    · intro j
      have := cube_mem.mp hx j
      by_cases h : j = i <;> simp [e, h] at * <;> omega
    · funext j
      by_cases h : j = i <;> simp [e, infraEmbed, infraUnit, h]
  · refine mem_image.mpr ⟨x - e, cube_mem.mpr ?_, ?_⟩
    · intro j
      have := cube_mem.mp hx j
      by_cases h : j = i <;> simp [e, h] at * <;> omega
    · funext j
      by_cases h : j = i <;> simp [e, infraEmbed, infraUnit, h]

/-- Each shell contains a representative of the connected marked set.
The argument allows different lifts at different radii. -/
theorem shell_path {L R : ℕ} [NeZero L] (_hR : 4 * R < L) (T : Finset (InfraSite L))
    (j : InfraSite L) (hj : j ∈ T)
    (hfar : j ∉ (Magnetization.cube R).image (infraEmbed L))
    (hc : (clusters (torusEdges L) T {0}).Nonempty) :
    ∃ x : ℕ → (Fin 3 → ℤ), ∀ l ∈ range (R+1), dist (x l) 0 = l ∧ infraEmbed L (x l) ∈ T := by
  classical
  obtain ⟨F,hF⟩ := hc
  obtain ⟨hsub,hspan⟩ := mem_filter.mp hF
  have hroot : (0 : InfraSite L) ∈ T := hspan.1 (mem_singleton_self _)
  have h0 : infraEmbed L 0 = 0 := by funext i; simp [infraEmbed]
  have H (l : ℕ) : ∃ x : Fin 3 → ℤ, l ∈ range (R+1) → dist x 0 = l ∧ infraEmbed L x ∈ T := by
    by_cases hl : l ∈ range (R+1)
    · suffices ∃ x : Fin 3 → ℤ, dist x 0 = l ∧ infraEmbed L x ∈ T by
        obtain ⟨x, hx⟩ := this
        exact ⟨x, fun _ => hx⟩
      cases l with
      | zero => exact ⟨0, by simp, h0 ▸ hroot⟩
      | succ r =>
        by_contra! hmiss
        let U := T ∩ (Magnetization.cube r).image (infraEmbed L)
        have hclose {y : InfraSite L} (hy : y ∈ T)
            (h : y ∈ (Magnetization.cube (r+1)).image (infraEmbed L)) : y ∈ U := by
          obtain ⟨x,hx,rfl⟩ := mem_image.mp h
          by_cases hin : x ∈ Magnetization.cube r
          · exact mem_inter.mpr ⟨hy, mem_image.mpr ⟨x,hin,rfl⟩⟩
          exact (hmiss x (shell_distance hx hin) hy).elim
        have hrootU : ({0} : Finset (InfraSite L)) ⊆ U := by
          apply singleton_subset_iff.mpr
          exact mem_inter.mpr ⟨hroot, mem_image.mpr ⟨0, cube_mem_norm.mpr (by simp),h0⟩⟩
        have hTU : T ⊆ U := by
          refine hspan.2 U (inter_subset_left) hrootU ?_
          rintro ⟨a,b⟩ he
          obtain ⟨hab, ha, hb⟩ := mem_filter.mp (mem_powerset.mp hsub he)
          obtain ⟨i,hi⟩ := mem_torusEdges.mp hab
          change a ∈ U ↔ b ∈ U
          constructor
          · intro hu
            obtain ⟨x, hx, heq⟩ := mem_image.mp (mem_inter.mp hu).2
            apply hclose hb
            rw [hi, ← heq]
            exact (shell_neighbour hx i).1
          · intro hu
            obtain ⟨x, hx, heq⟩ := mem_image.mp (mem_inter.mp hu).2
            apply hclose ha
            rw [show a = b - infraUnit L i by rw [hi, add_sub_cancel_right], ← heq]
            exact (shell_neighbour hx i).2
        apply hfar
        obtain ⟨x, hx, heq⟩ := mem_image.mp (mem_inter.mp (hTU hj)).2
        have hr : r ≤ R := by have := mem_range.mp hl; omega
        exact mem_image.mpr ⟨x, cube_mem_norm.mpr
          ((cube_mem_norm.mp hx).trans (by exact_mod_cast hr)),heq⟩
    · exact ⟨0, fun h => (hl h).elim⟩
  choose x hx using H
  exact ⟨x,hx⟩

end Magnetization
