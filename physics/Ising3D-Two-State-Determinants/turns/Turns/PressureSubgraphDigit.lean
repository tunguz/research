import Turns.PressureSmallBase

namespace Turns.Pressure
open Ising3D Finset

/-- Read the count of admissible `j`-edge subsets from a truncated binary
encoding. Every count fits into one block since the whole powerset fits. -/
theorem subgraph_digit {α : Type} [DecidableEq α] (G : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (b w j : ℕ)
    (hb : G.card < b) (hw : b * (j + 1) ≤ w) :
    ((G.powerset.filter P).filter (fun E ↦ E.card = j)).card =
      ((∑ E ∈ G.powerset.filter P, (2 ^ b) ^ E.card) % 2 ^ w / 2 ^ (b * j)) % 2 ^ b := by
  let F := G.powerset.filter P
  let S := insert j (F.image Finset.card)
  let c (k : ℕ) := (F.filter fun E ↦ E.card = k).card
  have hc : ∀ k ∈ S, c k < 2 ^ b := by
    intro k _
    have hF : F.card ≤ 2 ^ G.card := by
      rw [← card_powerset]
      exact card_filter_le _ _
    exact lt_of_le_of_lt ((card_filter_le _ _).trans hF) (Nat.pow_lt_pow_right one_lt_two hb)
  have hsum : ∑ E ∈ F, (2 ^ b) ^ E.card = ∑ k ∈ S, c k * (2 ^ b) ^ k := by
    rw [← sum_fiberwise_of_maps_to (s := F) (t := S) (g := Finset.card)
      (fun E hE ↦ mem_insert_of_mem (mem_image_of_mem _ hE)) (fun E ↦ (2 ^ b) ^ E.card)]
    refine sum_congr rfl fun k _ ↦ ?_
    unfold c
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun E hE ↦ ?_
    rw [(mem_filter.mp hE).2]
  have hd : 2 ^ (b * j) * 2 ^ b ∣ (2 : ℕ) ^ w := by
    rw [← pow_add, ← Nat.mul_succ]
    exact pow_dvd_pow _ hw
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self,
    pow_mul, hsum]
  exact (sum_mul_pow_div_pow_mod_of_injOn S id c (2 ^ b) hc (fun _ _ _ _ h ↦ h)
    j (mem_insert_self _ _)).symm

end Turns.Pressure
