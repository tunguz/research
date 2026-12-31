import Turns.PressureSubgraphMap
import Turns.PressureOrbit
import Turns.Pressure30Sweep
import Turns.PressureSweepProof

/-!
# Rotation-fixed subgraphs counted by the edge sweep

Each row of the sweep labels one representative bond. The injectivity of
the row-to-bond map keeps parallel edges distinct, and the orbit labels
give the two endpoint incidences used in the parity test.
-/

namespace Turns.Pressure.Degree30

open Ising3D Finset

/-- Count fixed subgraphs by testing the parity of the two labels of each edge. -/
theorem fixedCount_sweep (m : ℕ) (hm : m = 5 ∨ m = 6) (j : ℕ)
    [DecidablePred (Sweep.EvenSet (left m) (right m))] :
    fixedCount m j = ((((sweepEdges m).reverse.toFinset.powerset.filter
      (Sweep.EvenSet (left m) (right m))).filter (fun E ↦ E.card = 2 * j)).card : ℤ) := by
  classical
  rw [fixedCount_eq_reps, List.toFinset_reverse, ← sweepEdges_eq m hm]
  apply congrArg (fun k : ℕ ↦ (k : ℤ))
  refine subgraph_map _ srcBond srcBond_inj (fun F ↦ IsEvenSet (lift F))
    (Sweep.EvenSet (left m) (right m)) ?_ _
  intro F hF
  have hR : F.image srcBond ⊆ R m := by
    rw [← sweepEdges_eq m hm]
    exact image_subset_image hF
  have labels : ∀ x ∈ box (fun _ ↦ m), ∀ y ∈ box (fun _ ↦ m),
      orbitLabel m x = orbitLabel m y ↔
        x = y ∨ x = cycSite y ∨ x = cycSite (cycSite y) := by
    intro x hx y hy
    refine ⟨orbitLabel_inj m hm x y hx hy, ?_⟩
    rintro (rfl | rfl | rfl) <;> simp only [orbitLabel_rot]
  rw [even_lift_iff hR (orbitLabel m) labels]
  refine forall_congr' fun v ↦ ?_
  rw [sum_image srcBond_inj.injOn]
  rfl

/-- A 53-bit slot suffices up to the order used in the rotated cubes.
Bound each such coefficient by the number of edge subsets of its size. -/
theorem subgraph_digit_small {α : Type} [DecidableEq α] (G : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (j : ℕ)
    (hG : G.card ≤ 180) (hj : j ≤ 10) :
    ((G.powerset.filter P).filter (fun E ↦ E.card = j)).card =
      ((∑ E ∈ G.powerset.filter P, (2 ^ 53) ^ E.card) % 2 ^ 583 / 2 ^ (53 * j)) % 2 ^ 53 := by
  let A := G.powerset.filter P
  let F := A.filter fun E ↦ E.card ≤ j
  let S := insert j (F.image Finset.card)
  let c (k : ℕ) := (F.filter fun E ↦ E.card = k).card
  have hc : ∀ k ∈ S, c k < 2 ^ 53 := by
    intro k hk
    have hkj : k ≤ j := by
      rcases mem_insert.mp hk with rfl | h
      · exact le_rfl
      obtain ⟨E, hE, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hE).2
    have hs : F.filter (fun E ↦ E.card = k) ⊆ powersetCard k G := by
      intro E hE
      obtain ⟨hF, hcard⟩ := mem_filter.mp hE
      exact mem_powersetCard.mpr
        ⟨mem_powerset.mp (mem_filter.mp (mem_filter.mp hF).1).1, hcard⟩
    have hcard := card_le_card hs
    rw [card_powersetCard] at hcard
    refine lt_of_le_of_lt (hcard.trans (Nat.choose_le_choose _ hG)) ?_
    have hbound : ∀ i : Fin 11,
        (180 : ℕ).descFactorial i.val / i.val.factorial < 2 ^ 53 := by decide +kernel
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact hbound ⟨k, by omega⟩
  have he : A.filter (fun E ↦ E.card = j) = F.filter (fun E ↦ E.card = j) := by
    ext E
    simp only [F, mem_filter]
    exact ⟨fun ⟨h,e⟩ ↦ ⟨⟨h,e.le⟩,e⟩, fun ⟨⟨h,_⟩,e⟩ ↦ ⟨h,e⟩⟩
  have hhi : (2 ^ 53) ^ (j + 1) ∣ ∑ E ∈ A.filter (fun E ↦ ¬ E.card ≤ j),
      (2 ^ 53) ^ E.card := dvd_sum fun _ hE ↦
    pow_dvd_pow _ (lt_of_not_ge (mem_filter.mp hE).2)
  obtain ⟨q, hq⟩ := hhi
  have hsum : ∑ E ∈ F, (2 ^ 53) ^ E.card = ∑ k ∈ S, c k * (2 ^ 53) ^ k := by
    rw [← sum_fiberwise_of_maps_to (s := F) (t := S) (g := Finset.card)
      (fun E hE ↦ mem_insert_of_mem (mem_image_of_mem _ hE)) (fun E ↦ (2 ^ 53) ^ E.card)]
    refine sum_congr rfl fun k _ ↦ ?_
    unfold c
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun E hE ↦ ?_
    rw [(mem_filter.mp hE).2]

  have hd : 2 ^ (53 * j) * 2 ^ 53 ∣ (2 : ℕ) ^ 583 := by
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  rw [he, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self, pow_mul, ← sum_filter_add_sum_filter_not A
    (fun E ↦ E.card ≤ j), hq, pow_succ _ j, mul_assoc, Nat.add_mul_div_left _ _
    (by positivity), Nat.add_mul_mod_self_left, hsum]
  exact (sum_mul_pow_div_pow_mod_of_injOn S id c (2 ^ 53) hc (fun _ _ _ _ h ↦ h)
    j (mem_insert_self _ _)).symm

theorem fixedCount_eq (m : ℕ) (hm : m = 5 ∨ m = 6) (j : ℕ) (hj : j ≤ 5) :
    fixedCount m j = (readCount m j : ℤ) := by
  classical
  have hc : (sweepEdges m).reverse.toFinset.card ≤ 180 := by
    apply le_trans (List.toFinset_card_le _)
    rw [List.length_reverse]
    exact size_edges m hm
  rw [fixedCount_sweep m hm j, readCount, Sweep.run_eq _ _ (by decide) (by decide)
    _ (valid_edges m hm), subgraph_digit_small _ _ _ hc (by omega)]

theorem fixed_five : [fixedCount 5 1, fixedCount 5 2, fixedCount 5 3, fixedCount 5 4, fixedCount 5 5] =
    [4, 102, 924, 10554, 103872] := by
  have h := congrArg (List.map (fun k : ℕ ↦ (k : ℤ))) counts5
  rw [fixedCount_eq 5 (by decide) 1 (by decide),
    fixedCount_eq 5 (by decide) 2 (by decide),
    fixedCount_eq 5 (by decide) 3 (by decide),
    fixedCount_eq 5 (by decide) 4 (by decide),
    fixedCount_eq 5 (by decide) 5 (by decide)]
  exact h

theorem fixed_six : [fixedCount 6 1, fixedCount 6 2, fixedCount 6 3, fixedCount 6 4, fixedCount 6 5] =
    [5, 182, 1906, 28843, 355987] := by
  have h := congrArg (List.map (fun k : ℕ ↦ (k : ℤ))) counts6
  rw [fixedCount_eq 6 (by decide) 1 (by decide),
    fixedCount_eq 6 (by decide) 2 (by decide),
    fixedCount_eq 6 (by decide) 3 (by decide),
    fixedCount_eq 6 (by decide) 4 (by decide),
    fixedCount_eq 6 (by decide) 5 (by decide)]
  exact h

end Turns.Pressure.Degree30
