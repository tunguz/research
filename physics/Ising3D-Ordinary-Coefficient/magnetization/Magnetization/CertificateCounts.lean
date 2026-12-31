import Magnetization.CertificateComponents
import Magnetization.CertificateWeights

/-!
# Counting rooted clusters of up to five sites

Grow a cluster one site at a time. After j additions there are at least j
internal edges, so the next site has at most 6 + 4j possible locations.
For j ≤ 4 the product of these branching bounds is at most the coefficient
used by the small-cluster estimate of Section 5.
-/

namespace Magnetization.Certificate.Inner

open Magnetization.Certificate.Outer Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : Finset V) (x : V)

/-- The nonoccupied sites adjacent to the current cluster. -/
private def fringe (S : Finset V) := (A \ S) \ rest G A S

private lemma mem_fringe {S : Finset V} {y : V} :
    y ∈ fringe G A S ↔ y ∈ A ∧ y ∉ S ∧ ∃ i ∈ S, G.Adj i y := by
  simp only [fringe, rest, mem_sdiff, mem_filter]
  grind

private def grow : ℕ → Finset (Finset V)
  | 0 => {{x}}
  | j + 1 => (grow j).biUnion fun S ↦ (fringe G A S).image (fun y ↦ insert y S)

private lemma grow_invariant (hx : x ∈ A) {j : ℕ} {S : Finset V}
    (hs : S ∈ grow G A x j) : S ⊆ A ∧ S.card = j + 1 ∧ j ≤ edgeCount G S := by
  induction j generalizing S with
  | zero =>
    simp only [grow, mem_singleton] at hs
    subst S
    simp [hx]
  | succ j ih =>
    rw [grow] at hs
    obtain ⟨U, hu, h⟩ := mem_biUnion.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    obtain ⟨hya, hyu, i, hi, hij⟩ := (mem_fringe G A).mp hy
    obtain ⟨hua, hc, he⟩ := ih hu
    refine ⟨insert_subset hya hua, by rw [card_insert_of_notMem hyu, hc], ?_⟩
    rw [edgeCount_insert G U y hyu]
    have hp : 0 < (nbr G U y).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hij.symm⟩⟩
    omega

/-- Take any prefix of the required size in a connected subset. -/
private lemma grow_prefix {S : Finset V} (hs : S ⊆ A) (hr : Rooted G x S)
    {j : ℕ} (hj : j < S.card) :
    ∃ U ∈ grow G A x j, U ⊆ S ∧ x ∈ U := by
  induction j with
  | zero =>
    exact ⟨{x}, by simp [grow], singleton_subset_iff.mpr hr.1, mem_singleton_self _⟩
  | succ j ih =>
    obtain ⟨U, hu, hus, hxu⟩ := ih (by omega)
    have hc := (grow_invariant G A x (hs hr.1) hu).2.1
    have h : ∃ i ∈ U, ∃ y ∈ S, G.Adj i y ∧ y ∉ U := by
      by_contra! hn
      have := hr.2 U hus hxu hn
      subst U
      omega
    obtain ⟨i, hi, y, hy, hij, hyu⟩ := h
    refine ⟨insert y U, ?_, insert_subset hy hus, mem_insert_of_mem hxu⟩
    rw [grow]
    exact mem_biUnion.mpr ⟨U, hu, mem_image.mpr
      ⟨y, (mem_fringe G A).mpr ⟨hs hy, hyu, i, hi, hij⟩, rfl⟩⟩

private lemma growth_bound (hx : x ∈ A) (hdeg : ∀ i ∈ A, (nbr G A i).card ≤ 6)
    (j : ℕ) : (grow G A x j).card ≤ ∏ i ∈ range j, (6 + 4 * i) := by
  induction j with
  | zero => simp [grow]
  | succ j ih =>
    rw [grow, prod_range_succ]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _S ∈ grow G A x j, (6 + 4 * j) := by
        refine sum_le_sum fun S hs ↦ card_image_le.trans ?_
        obtain ⟨hsa, hc, he⟩ := grow_invariant G A x hx hs
        obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
        have hrest := (rest_size G hdeg hsa hv).2
        have hsub : rest G A S ⊆ A \ S :=
          fun _ h ↦ mem_sdiff.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
        rw [fringe, card_sdiff_of_subset hsub, card_sdiff_of_subset hsa]
        rw [card_erase_of_mem (hsa hv)] at hrest
        omega
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ ih

/-- The small-cluster counting bound for any graph of maximum degree six. -/
theorem count_bound (hdeg : ∀ i ∈ A, (nbr G A i).card ≤ 6) (j : ℕ) (hj : j < 5) :
    ((clusters G A x).filter (fun S ↦ S.card - 1 = j)).card ≤ 6 ^ j * trees j := by
  by_cases hx : x ∈ A
  · have sub : (clusters G A x).filter (fun S ↦ S.card - 1 = j) ⊆ grow G A x j := by
      intro S h
      obtain ⟨hs, hc⟩ := mem_filter.mp h
      obtain ⟨hsa, hr⟩ := (mem_clusters G).mp hs
      have hpos := card_pos.mpr (show S.Nonempty from ⟨x, hr.1⟩)
      obtain ⟨U, hu, hus, _⟩ := grow_prefix G A x hsa hr (j := j) (by omega)
      have hu' := (grow_invariant G A x hx hu).2.1
      rwa [← eq_of_subset_of_card_le hus (by omega)]
    refine (card_le_card sub).trans ((growth_bound G A x hx hdeg j).trans ?_)
    interval_cases j <;> norm_num [prod_range_succ, trees]
  · have he : clusters G A x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨hsa, hr⟩ := (mem_clusters G).mp hs
      exact hx (hsa hr.1)
    simp [he]

end Magnetization.Certificate.Inner
