import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Active-axis visits in the leading principal coefficients

In §5 of `research/directional_turns/cyclic.md`, discard the visits in the
second state of a trace word. The length of the remaining word is the weight.
An active axis visited `m` times supplies pole order at most `m - 1`
(truncated at zero). Here this pole bound is input. We count all cyclically
indexed pure γ words attaining the bound at weight ten and pole order eight.
-/

namespace Turns.Leading

open Finset

variable {n : ℕ}

/-- Visits in the first state only. -/
def visits (w : Fin n → Fin 3) (j : Fin 3) : ℕ := #{i | w i = j}

def usedAxes (w : Fin n → Fin 3) : Finset (Fin 3) :=
  univ.filter fun j => 0 < visits w j

def poleBound (w : Fin n → Fin 3) : ℕ := ∑ j, (visits w j - 1)

lemma mem_usedAxes {w : Fin n → Fin 3} {j : Fin 3} :
    j ∈ usedAxes w ↔ ∃ i, w i = j := by
  simp [usedAxes, visits, card_pos, Finset.Nonempty]

lemma axis_used (w : Fin n → Fin 3) (i : Fin n) : w i ∈ usedAxes w :=
  mem_usedAxes.mpr ⟨i, rfl⟩

lemma visits_sum (w : Fin n → Fin 3) : ∑ j, visits w j = n := by
  simpa [visits] using sum_fiberwise univ w (fun _ => (1 : ℕ))

/-- Each axis used in the first state costs one unit of pole order. -/
theorem weight_eq (w : Fin n → Fin 3) : poleBound w + (usedAxes w).card = n := by
  calc
    _ = poleBound w + ∑ _j ∈ usedAxes w, (1 : ℕ) := by simp
    _ = ∑ j, visits w j := by
      unfold poleBound usedAxes
      rw [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      split <;> omega
    _ = n := visits_sum w

theorem weight_ge {w : Fin n → Fin 3} {k : ℕ} {p : Fin 3 → ℕ}
    (hk : k ≤ ∑ j, p j) (hp : ∀ j, p j ≤ visits w j - 1) :
    k + (usedAxes w).card ≤ n := by
  have h : k ≤ poleBound w := hk.trans (sum_le_sum fun j _ => hp j)
  have := weight_eq w
  omega

theorem positivePole_weight {w : Fin n → Fin 3} {k : ℕ} (h0 : 0 < k)
    (hk : k ≤ poleBound w) : k + 1 ≤ n := by
  have hw := weight_eq w
  have h : 0 < (usedAxes w).card := card_pos.mpr ⟨_, axis_used w ⟨0, by omega⟩⟩
  omega

theorem distinctAxes_weight {w : Fin n → Fin 3} {k : ℕ} (hk : k ≤ poleBound w)
    {i j : Fin n} (hij : w i ≠ w j) : k + 2 ≤ n := by
  have hw := weight_eq w
  have hc : ¬ (usedAxes w).card ≤ 1 :=
    fun h => hij (card_le_one.mp h _ (axis_used w i) _ (axis_used w j))
  omega

/-- At minimum weight all first-state visits use the same axis, ruling out
an off-diagonal first-state factor γ. -/
theorem leastWeight_constant {w : Fin n → Fin 3} {k : ℕ} (hk : k ≤ poleBound w)
    (hn : n = k + 1) (i j : Fin n) : w i = w j := by
  by_contra hij
  have := distinctAxes_weight hk hij
  omega

section Trace

/- A is the set of positions in the first state, σ is the cyclic successor,
and a gives the axes. The bookkeeping works for every permutation. -/
variable (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (a : Fin n → Fin 3)

/-- Positions immediately preceding a visit to the first state. -/
def beforeActive : Finset (Fin n) := univ.filter fun i => σ i ∈ A

/-- The two types of changes of state occur equally often, so ξ and η
enter through their product. -/
theorem xi_eta_counts : #(A \ beforeActive A σ) = #(beforeActive A σ \ A) := by
  apply card_sdiff_comm
  symm
  exact card_equiv σ fun i => by simp [beforeActive]

/-- The three summands count α, γ and κ respectively. -/
theorem trace_weight :
    #{i ∈ A ∩ beforeActive A σ | a i = a (σ i)} +
    #{i ∈ A ∩ beforeActive A σ | a i ≠ a (σ i)} +
    #(A \ beforeActive A σ) = A.card := by
  rw [card_filter_add_card_filter_not, card_inter_add_card_sdiff]

/-- Enumerate the active axes in any order, used only to count visits. -/
noncomputable def activeWord (A : Finset (Fin n)) (a : Fin n → Fin 3) :
    Fin A.card → Fin 3 := fun i => a (A.equivFin.symm i).val

theorem leastWeight_noGamma {k : ℕ} (hk : k ≤ poleBound (activeWord A a))
    (hn : A.card = k + 1) :
    #{i ∈ A ∩ beforeActive A σ | a i ≠ a (σ i)} = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  simp only [mem_filter, mem_inter, beforeActive, mem_univ, true_and] at hi
  apply hi.2
  have h := leastWeight_constant hk hn (A.equivFin ⟨i, hi.1.1⟩) (A.equivFin ⟨σ i, hi.1.2⟩)
  simpa [activeWord] using h

end Trace

def alternating (a b : Fin 3) (i : Fin 10) : Fin 3 :=
  if i.val % 2 = 0 then a else b

/-- A pure γ word capable of contributing at order eight. The final
transition back to the first visit is included by addition in `Fin 10`. -/
def PureTen (w : Fin 10 → Fin 3) : Prop :=
  (∀ i, w i ≠ w (i + 1)) ∧ 8 ≤ poleBound w

instance (w : Fin 10 → Fin 3) : Decidable (PureTen w) := by
  unfold PureTen
  infer_instance

lemma PureTen.first_ne {w : Fin 10 → Fin 3} (h : PureTen w) : w 0 ≠ w 1 := h.1 0

lemma PureTen.axes {w : Fin 10 → Fin 3} (h : PureTen w) :
    usedAxes w = {w 0, w 1} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff, axis_used]
  · rw [card_pair h.first_ne]
    have := weight_eq w
    have := h.2
    omega

theorem PureTen.pole_eq {w : Fin 10 → Fin 3} (h : PureTen w) : poleBound w = 8 := by
  have hw := weight_eq w
  rw [h.axes, card_pair h.first_ne] at hw
  omega

theorem PureTen.alternates {w : Fin 10 → Fin 3} (h : PureTen w) :
    w = alternating (w 0) (w 1) := by
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hi : w i.castSucc ≠ w i.succ := by
      have heq : i.castSucc + 1 = i.succ := by
        apply Fin.ext
        rw [Fin.val_add_one, ite_eq_right (Fin.castSucc_ne_last i)]
        rfl
      exact heq ▸ h.1 i.castSucc
    have hj := axis_used w i.succ
    rw [h.axes, mem_insert, mem_singleton] at hj
    simp only [alternating, Fin.val_castSucc, Fin.val_succ] at ih ⊢
    split at ih <;> split <;> omega

lemma alternating_visits {a b : Fin 3} (hab : a ≠ b) :
    visits (alternating a b) a = 5 ∧ visits (alternating a b) b = 5 := by
  constructor
  · simp [visits, alternating, hab.symm]
    decide
  · simp [visits, alternating, hab]
    decide

theorem PureTen.visit_counts {w : Fin 10 → Fin 3} (h : PureTen w) :
    visits w (w 0) = 5 ∧ visits w (w 1) = 5 := by
  have hv := alternating_visits h.first_ne
  rwa [← h.alternates] at hv

lemma pureTen_alternating {a b : Fin 3} (hab : a ≠ b) : PureTen (alternating a b) := by
  constructor
  · intro i
    unfold alternating
    rw [Fin.val_add_one]
    have : (Fin.last 9).val = 9 := rfl
    split_ifs <;> omega
  · have hs : usedAxes (alternating a b) ⊆ {a, b} := by
      intro j hj
      obtain ⟨i, rfl⟩ := mem_usedAxes.mp hj
      unfold alternating
      split <;> simp
    have hc := card_le_card hs
    rw [card_pair hab] at hc
    have := weight_eq (alternating a b)
    omega

/-- The starting axis and the next axis specify the entire indexed trace word. -/
def pureTenEquiv : {w : Fin 10 → Fin 3 // PureTen w} ≃
    {p : Fin 3 × Fin 3 // p.1 ≠ p.2} where
  toFun w := ⟨(w.val 0, w.val 1), w.property.first_ne⟩
  invFun p := ⟨alternating p.val.1 p.val.2, pureTen_alternating p.property⟩
  left_inv w := Subtype.ext w.property.alternates.symm
  right_inv _ := rfl

theorem pureTen_count : Fintype.card {w : Fin 10 → Fin 3 // PureTen w} = 6 := by
  rw [Fintype.card_congr pureTenEquiv]
  decide

/-- The numerator of the one-axis constant term evaluated at `X = 1`. -/
def axisNumerator (m : ℕ) : ℕ := ∑ i ∈ range m, (m - 1).choose i ^ 2

lemma axisNumerator_succ (m : ℕ) :
    axisNumerator (m + 1) = Nat.choose (2 * m) m := by
  simpa [axisNumerator] using Nat.sum_range_choose_sq m

theorem PureTen.numerator {w : Fin 10 → Fin 3} (h : PureTen w) :
    ∏ j ∈ usedAxes w, axisNumerator (visits w j) = Nat.choose 8 4 ^ 2 := by
  rw [h.axes, prod_pair h.first_ne, h.visit_counts.1, h.visit_counts.2,
    axisNumerator_succ 4, sq]

/-- The pole order is exactly eight on each of the six contributing words.
Compute the numerator sum before dividing by the trace divisor `3 * 10`,
so the identity holds over the naturals prior to reduction at three. -/
theorem pureTen_coefficient :
    (∑ w : {w : Fin 10 → Fin 3 // PureTen w},
      ∏ j ∈ usedAxes w.val, axisNumerator (visits w.val j)) = 3 * 10 * 980 := by
  calc
    _ = ∑ _w : {w : Fin 10 → Fin 3 // PureTen w}, Nat.choose 8 4 ^ 2 :=
      sum_congr rfl fun w _ => w.property.numerator
    _ = _ := by
      rw [sum_const, card_univ, pureTen_count]
      decide

end Turns.Leading
