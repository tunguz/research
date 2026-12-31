import Turns.PressureTransferDigits

/-!
# Smaller digits for truncated box transfers

Only the counts up to the requested degree must fit in their digits.
A bound by the number of edge subsets of each cardinality suffices.
Since every even subgraph of a free box has an even number of edges,
we may also use the adjacent odd position to store a count.
-/

namespace Turns.Pressure
open Ising3D Finset

private theorem isoCount_card (L W Z j : ℕ) :
    isoCount L W Z j =
      ((evenSubsets (bonds (box ![L, W, Z]))).filter fun E ↦ j = E.card / 2).card := by
  apply Nat.cast_injective (R := ℤ)
  rw [← isoCount_eq, isoPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, sum_boole]

theorem isoCount_le_choose (L W Z j : ℕ) :
    isoCount L W Z j ≤ (boxNb L W Z).choose (2 * j) := by
  let Λ := box ![L, W, Z]
  have hsub : (evenSubsets (bonds Λ)).filter (fun E ↦ j = E.card / 2) ⊆
      powersetCard (2 * j) (bonds Λ) := by
    intro E hE
    obtain ⟨hG, he⟩ := mem_filter.mp hE
    obtain ⟨hs, hev⟩ := mem_evenSubsets.mp hG
    exact mem_powersetCard.mpr ⟨hs, by rw [he, Nat.two_mul_div_two_of_even (isoPoly_even_card hev)]⟩
  have hcard := card_le_card hsub
  rw [card_powersetCard] at hcard
  rw [isoCount_card]
  exact hcard.trans (Nat.choose_le_choose _ (card_bonds_box_le_boxNb L W Z))

/-- The coefficient of degree `2 * j` occupies a pair of base-`2^b` digits.
Higher-degree contributions disappear under reduction. -/
theorem isoCount_small_even (L W Z b j : ℕ)
    (hb : ∀ k ≤ 2 * j, (boxNb L W Z).choose k < 2 ^ (2 * b)) :
    isoCount L W Z j = (stripModel W Z (2 ^ b) (2 ^ b) (2 ^ b) L /
      2 ^ (b * (2 * j))) % 2 ^ (2 * b) := by
  classical
  let Λ := box ![L, W, Z]
  let G := evenSubsets (bonds Λ)
  let B := 2 ^ b
  let D := 2 ^ (2 * b)
  let F := G.filter fun E ↦ E.card / 2 ≤ j
  have hc : ∀ k ∈ range (j + 1), isoCount L W Z k < D := by
    intro k hk
    have := mem_range.mp hk
    exact lt_of_le_of_lt (isoCount_le_choose L W Z k) (hb (2 * k) (by omega))
  have hcode : stripModel W Z B B B L = ∑ E ∈ G, D ^ (E.card / 2) := by
    have h := eval_htPolynomial_box_eq_stripModel L W Z (fun _ ↦ B)
    simp only [htPolynomial, evenSubgraphs_eq_evenSubsets, map_sum, map_prod,
      MvPolynomial.eval_X, prod_const] at h
    trans ∑ E ∈ G, B ^ E.card
    · simp only [G, Λ] at h ⊢
      exact_mod_cast h.symm
    refine sum_congr rfl fun E hE ↦ ?_
    have hD : D = B ^ 2 := by rw [show D = 2 ^ (2 * b) from rfl, mul_comm, pow_mul]
    rw [hD, ← pow_mul B 2 (E.card / 2),
      Nat.two_mul_div_two_of_even (isoPoly_even_card (mem_evenSubsets.mp hE).2)]
  have hlo : ∑ E ∈ F, D ^ (E.card / 2) =
      ∑ k ∈ range (j + 1), isoCount L W Z k * D ^ k := by
    rw [← sum_fiberwise_of_maps_to (s := F) (t := range (j + 1)) (g := fun E ↦ E.card / 2)
      (fun E hE ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hE).2))
      (fun E ↦ D ^ (E.card / 2))]
    refine sum_congr rfl fun k hk ↦ ?_
    have heq : G.filter (fun E ↦ k = E.card / 2) = F.filter (fun E ↦ E.card / 2 = k) := by
      ext E
      simp only [F, mem_filter]
      have := mem_range.mp hk
      constructor
      · rintro ⟨hG, he⟩
        exact ⟨⟨hG, by omega⟩, he.symm⟩
      · rintro ⟨⟨hG, -⟩, he⟩
        exact ⟨hG, he.symm⟩
    rw [isoCount_card, heq, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun E hE ↦ ?_
    rw [(mem_filter.mp hE).2]
  have hhi : D ^ (j + 1) ∣ ∑ E ∈ G.filter (fun E ↦ ¬ E.card / 2 ≤ j), D ^ (E.card / 2) :=
    dvd_sum fun _ hE ↦ pow_dvd_pow _ (lt_of_not_ge (mem_filter.mp hE).2)
  obtain ⟨q, hq⟩ := hhi
  have hD : 0 < D := pow_pos two_pos _
  have hpow : 2 ^ (b * (2 * j)) = D ^ j := by
    rw [← mul_assoc, mul_comm b 2, pow_mul]
  rw [hpow, hcode, ← sum_filter_add_sum_filter_not G (fun E ↦ E.card / 2 ≤ j),
    hq, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hD _),
    Nat.add_mul_mod_self_left, hlo]
  exact (sum_mul_pow_div_pow_mod_of_injOn _ id (isoCount L W Z) D hc
    (fun _ _ _ _ h ↦ h) _ (mem_range.mpr (Nat.lt_succ_self _))).symm

end Turns.Pressure
