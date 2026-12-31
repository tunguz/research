import Magnetization.RCBase
import Ising.Shared.Lattice.Currents.DoubleClusterDefs

/-!
# Counting the two vacuum colours of a connected total current

Each choice of `k` of the `n` labelled copies of one bond contributes the
coefficient `n.choose k`. Summing the product of these coefficients with
the parity constraint uses the spin signs as characters. A connected
support leaves exactly two constant sign assignments, including when the
sole vertex is isolated.
-/

namespace Magnetization.RC

open Ising3D Finset Classical

variable {V : Type} [DecidableEq V]

/-- The spin sum enforces even first-colour degrees at all vertices. -/
private theorem sign_projection (A : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A) (n : E → ℕ) :
    (∑ S ∈ A.powerset, ∏ e : E, pairSpin S e ^ n e) =
      if currentSources E n = ∅ then (2 : ℝ) ^ A.card else 0 := by
  have hp := currentSources_eq_iff A E (fun e he ↦ (hE e he).2) ∅ (empty_subset _) n
  simp only [coe_empty, notMem_empty, ↓reduceIte, add_zero] at hp
  simp_rw [prod_pairSpin_pow A E hE]
  rw [sum_powerset_prod_spin_pow_aux]
  exact if_congr hp.symm rfl rfl

private theorem sign_expansion (E : Finset (Sym2 V)) (m : E → ℕ) (S : Finset V) :
    (∏ e : E, (pairSpin S e + 1) ^ m e) =
      ∑ n ∈ Fintype.piFinset (fun e : E ↦ range (m e + 1)),
        (∏ e : E, pairSpin S e ^ n e) * ((∏ e, (m e).choose (n e) : ℕ) : ℝ) := by
  simp only [add_pow, one_pow, mul_one, Nat.cast_prod, ← prod_mul_distrib]
  exact prod_univ_sum (fun e : E ↦ range (m e + 1))
    (fun (e : E) (k : ℕ) ↦ pairSpin S e ^ k * (m e).choose k)

private theorem sign_constant (E : Finset (Sym2 V)) (m : E → ℕ) (S : Finset V)
    (hn : (∏ e : E, (pairSpin S e + 1) ^ m e) ≠ 0) {x y : V}
    (hr : (currentGraph E m).Reachable x y) : x ∈ S ↔ y ∈ S := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | @tail u v _ hadj ih =>
    rw [ih]
    rw [currentGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hadj
    obtain ⟨⟨he, hpos⟩, _⟩ := hadj
    apply (quickDoubleCluster_pairSpin_eq_one_iff S _ _).mp
    rcases quickDoubleCluster_pairSpin_eq S s(u, v) with h | h
    · exact h
    · apply (hn (prod_eq_zero (mem_univ (⟨s(u, v), he⟩ : E)) ?_)).elim
      simp only [h, neg_add_cancel, zero_pow hpos.ne']

private theorem sign_sum_connected (A : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A) (ha : A.Nonempty) (m : E → ℕ)
    (hc : conn A (currentGraph E m)) :
    (∑ S ∈ A.powerset, ∏ e : E, (pairSpin S e + 1) ^ m e) =
      (2 : ℝ) ^ ((∑ e, m e) + 1) := by
  have hsub : ({∅, A} : Finset (Finset V)) ⊆ A.powerset := by
    intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl <;> simp
  rw [← sum_subset hsub, sum_pair ha.ne_empty.symm]
  · have h1 : ∀ e : E, pairSpin A e = 1 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [quickDoubleCluster_pairSpin_eq_one_iff]
        exact iff_of_true ((hE _ he).2 x (Sym2.mem_mk_left x y))
          ((hE _ he).2 y (Sym2.mem_mk_right x y))
    have h0 : ∀ e : E, pairSpin (∅ : Finset V) e = 1 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => simp [quickDoubleCluster_pairSpin_eq_one_iff]
    simp only [h0, h1, one_add_one_eq_two, prod_pow_eq_pow_sum, pow_succ, mul_two]
  · intro S hS hne
    simp only [mem_insert, mem_singleton, not_or] at hne
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hne.1
    by_contra hn
    exact hne.2 (Subset.antisymm (mem_powerset.mp hS) fun y hy ↦
      (sign_constant E m S hn (hc x (mem_powerset.mp hS hx) y hy)).mp hx)

/-- Count labelled allocations with an even first colour in a connected
union. For an even union, the second colour is then automatically even.
The equation is cross-multiplied to avoid truncated subtraction. -/
theorem labelled_allocations (A : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A) (ha : A.Nonempty) (m : E → ℕ)
    (hc : conn A (currentGraph E m)) :
    2 ^ A.card * (∑ n ∈ (Fintype.piFinset fun e : E ↦ range (m e + 1))
      with currentSources E n = ∅, ∏ e, (m e).choose (n e)) =
      2 ^ ((∑ e, m e) + 1) := by
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [← sign_sum_connected A E hE ha m hc]
  simp_rw [sign_expansion E m]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← sum_mul, sign_projection A E hE n]
  split_ifs <;> simp

/-- A colour choice is a subset of the individually labelled copies
at each edge. Recording only multiplicities gives the binomial weights. -/
theorem colour_choice_card (E : Finset (Sym2 V)) (m : E → ℕ) (B : Set V) :
    #{L : (e : E) → Finset (Fin (m e)) | currentSources E (fun e ↦ (L e).card) = B} =
      ∑ n ∈ (Fintype.piFinset fun e : E ↦ range (m e + 1))
        with currentSources E n = B, ∏ e, (m e).choose (n e) := by
  let sizes := fun (L : (e : E) → Finset (Fin (m e))) (e : E) ↦ (L e).card
  let labels : Finset ((e : E) → Finset (Fin (m e))) := {L : (e : E) → Finset (Fin (m e)) | currentSources E (sizes L) = B}
  let alloc := {n ∈ (Fintype.piFinset fun e : E ↦ range (m e + 1)) |
    currentSources E n = B}
  have hm : Set.MapsTo sizes ↑labels ↑alloc := by
    intro L hL
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun e ↦ ?_, (mem_filter.mp hL).2⟩
    rw [mem_range, Nat.lt_succ_iff]
    simpa only [Fintype.card_fin] using card_le_univ (L e)
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun n hn ↦ ?_
  have he : {L ∈ labels | sizes L = n} =
      Fintype.piFinset fun e : E ↦ powersetCard (n e) (univ : Finset (Fin (m e))) := by
    ext L
    simp only [labels, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_powersetCard,
      subset_univ]
    constructor
    · exact fun ⟨_, h⟩ e ↦ congrFun h e
    · intro h
      have heq : sizes L = n := funext h
      exact ⟨heq.symm ▸ (mem_filter.mp hn).2, heq⟩
  rw [he, Fintype.card_piFinset]
  simp only [card_powersetCard, card_univ, Fintype.card_fin]

/-- For an even connected total current of size `l`, exactly
`2^(l + 1 - |A|)` labelled allocations are vacuum in both colours. -/
theorem vacuum_colour_count (A : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A) (ha : A.Nonempty) (m : E → ℕ)
    (hc : conn A (currentGraph E m)) (hm : currentSources E m = ∅) :
    #{L : (e : E) → Finset (Fin (m e)) |
      currentSources E (fun e ↦ (L e).card) = ∅ ∧
      currentSources E (m - fun e ↦ (L e).card) = ∅} =
    2 ^ ((∑ e, m e) + 1 - A.card) := by
  have h : ∀ L : (e : E) → Finset (Fin (m e)), currentSources E (fun e ↦ (L e).card) = ∅ →
      currentSources E (m - fun e ↦ (L e).card) = ∅ := by
    intro L hL
    let n : E → ℕ := fun e ↦ (L e).card
    have hle : n ≤ m := fun e ↦ by simpa only [Fintype.card_fin] using card_le_univ (L e)
    have hs := currentSources_add E (m - n) n
    change currentSources E n = ∅ at hL
    rw [tsub_add_cancel_of_le hle, hm, hL, ← Set.bot_eq_empty, symmDiff_bot] at hs
    exact hs.symm
  simp_rw [fun L ↦ and_iff_left_of_imp (h L)]
  rw [colour_choice_card]
  have hcard := labelled_allocations A E hE ha m hc
  have hle : A.card ≤ (∑ e, m e) + 1 := by
    rw [← Nat.pow_le_pow_iff_right (a := 2) (by decide), ← hcard]
    have hp := (pow_pos (by decide : 0 < 2) ((∑ e, m e) + 1) : 0 < (2 : ℕ) ^ _)
    rw [← hcard, Nat.mul_pos_iff_of_pos_left (by positivity)] at hp
    exact Nat.le_mul_of_pos_right _ hp
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ A.card)
    (hcard.trans (by rw [← pow_add, Nat.add_sub_of_le hle]))

omit [DecidableEq V] in
private theorem weight_double (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (m : E → ℕ) :
    currentWeight E (fun e ↦ 2 * J e) m =
      2 ^ (∑ e, m e) * currentWeight E J m := by
  simp only [currentWeight, mul_pow, mul_div_assoc, prod_mul_distrib, prod_pow_eq_pow_sum]

/-- Double vacuum mass with connected union as a single connected
vacuum mass with doubled couplings. -/
theorem connected_double_eq (A : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A) (ha : A.Nonempty)
    (hJ : ∀ e ∈ E, 0 ≤ J e) :
    doubleCurrentWeight E J ∅ ∅ (conn A) =
      2 / (2 : ℝ) ^ A.card * event E (fun e ↦ 2 * J e) ∅ (conn A) := by
  rw [doubleCurrentWeight_eq_tsum E J hJ, event, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp only [symmDiff_self, Set.bot_eq_empty, Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h : conn A (currentGraph E m) ∧ currentSources E m = ∅
  · rw [ite_eq_left h, ite_eq_left h.symm, ← sum_choose_sources_eq, weight_double]
    have hcard := congrArg (Nat.cast : ℕ → ℝ) (labelled_allocations A E hE ha m h.1)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hcard
    field_simp
    linear_combination currentWeight E J m * hcard
  · rw [ite_eq_right h, ite_eq_right (mt And.symm h), mul_zero]

end Magnetization.RC
