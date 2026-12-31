import Turns.LeadingTrace
import Turns.ReversalFirstParameters

/-!
# Counting active-axis visits at the first pole

For a word in the six compressed states the variable pair ξη accounts for
two changes of label on different axes. Same-axis changes consume both a
fast visit and a slow visit on their common axis. This gives the minimum
of the two exponents in the weight, even if they differ.

The statements use an arbitrary permutation as the successor map, in
particular the cyclic shift appearing in the matrix trace. The order on
each individual axis is signed to retain forced zeros at τ = 0.
-/

namespace Turns.ReversalFirst

open Finset
open Leading (TraceIndex beforeActive)

variable (w : TraceIndex)

def fast (j : Fin 3) := #{i ∈ w.active | w.axis i = j}
def slow (j : Fin 3) := #{i ∈ w.activeᶜ | w.axis i = j}
def used := univ.filter fun j => 0 < fast w j

def count₁ := #{i ∈ w.active \ w.before | w.axis i = w.axis (w.next i)}
def count₂ := #{i ∈ w.before \ w.active | w.axis i = w.axis (w.next i)}
def countξ := #{i ∈ w.active \ w.before | w.axis i ≠ w.axis (w.next i)}
def countη := #{i ∈ w.before \ w.active | w.axis i ≠ w.axis (w.next i)}
def pairs := min (countξ w) (countη w)

def weight := w.countα + pairs w + w.countγ

def Supports (k : ℕ) : Prop :=
  k + (used w).card ≤ ∑ j, (fast w j - min (fast w j) (slow w j))

private theorem size_eq (s : Finset (Fin w.len)) :
    #s = ∑ j, #{i ∈ s | w.axis i = j} := by
  simpa using (sum_fiberwise s w.axis (fun _ => (1 : ℕ))).symm

private theorem subset_bound (s : Finset (Fin w.len)) (β : Bool)
    (he : ∀ i ∈ s, w.axis i = w.axis (w.next i))
    (h₁ : ∀ i ∈ s, i ∈ w.active ↔ β = true)
    (h₂ : ∀ i ∈ s, w.next i ∈ w.active ↔ β = false) :
    #s ≤ ∑ j, min (fast w j) (slow w j) := by
  rw [size_eq w s]
  refine sum_le_sum ?_
  intro j _
  have h₃ (t : Finset (Fin w.len)) (hs : ∀ i ∈ s, i ∈ t) :
      #{i ∈ s | w.axis i = j} ≤ #{i ∈ t | w.axis i = j} := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨hs i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have h₄ (t : Finset (Fin w.len)) (hs : ∀ i ∈ s, w.next i ∈ t) :
      #{i ∈ s | w.axis i = j} ≤ #{i ∈ t | w.axis i = j} := by
    refine card_le_card_of_injOn w.next ?_ w.next.injective.injOn
    intro i hi
    obtain ⟨hi, hj⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hs i hi, (he i hi).symm.trans hj⟩
  cases β
  · exact le_min (h₄ _ (fun i hi => (h₂ i hi).mpr rfl))
      (h₃ _ (fun i hi => mem_compl.mpr fun h => Bool.false_ne_true ((h₁ i hi).mp h)))
  · exact le_min (h₃ _ (fun i hi => (h₁ i hi).mpr rfl))
      (h₄ _ (fun i hi => mem_compl.mpr fun h => Ne.symm Bool.false_ne_true ((h₂ i hi).mp h)))

private theorem before_iff (i : Fin w.len) : i ∈ w.before ↔ w.next i ∈ w.active := by
  simp [TraceIndex.before, beforeActive]

/-- The transitions from fast to slow on the same axis use distinct visits
in both labels. -/
theorem count₁_le : count₁ w ≤ ∑ j, min (fast w j) (slow w j) := by
  refine subset_bound w _ true (fun _ h => (mem_filter.mp h).2) ?_ ?_
  · exact fun _ h => ⟨fun _ => rfl, fun _ => (mem_sdiff.mp (mem_filter.mp h).1).1⟩
  · intro i hi
    have h := (mem_sdiff.mp (mem_filter.mp hi).1).2
    rw [← before_iff w i]
    simp [h]

/-- The reverse count needs a separate injection. -/
theorem count₂_le : count₂ w ≤ ∑ j, min (fast w j) (slow w j) := by
  refine subset_bound w _ false (fun _ h => (mem_filter.mp h).2) ?_ ?_
  · intro i hi
    have h := (mem_sdiff.mp (mem_filter.mp hi).1).2
    simp [h]
  · intro i hi
    exact ⟨fun _ => rfl, fun _ => (before_iff w i).mp (mem_sdiff.mp (mem_filter.mp hi).1).1⟩

theorem weight_reduction :
    weight w + max (count₁ w) (count₂ w) = w.active.card := by
  have he := w.weight
  have hx : count₁ w + countξ w = w.countξ :=
    card_filter_add_card_filter_not _
  have hy : count₂ w + countη w = w.countξ := by
    rw [show w.countξ = #(w.before \ w.active) from Leading.xi_eta_counts w.active w.next]
    exact card_filter_add_card_filter_not _
  unfold weight pairs
  omega

theorem axis_weight :
    (∑ j, (fast w j - min (fast w j) (slow w j))) ≤ weight w := by
  rw [sum_tsub_distrib _ fun _ _ => min_le_left _ _, show ∑ j, fast w j = #w.active from
    (size_eq w w.active).symm]
  have := weight_reduction w
  have := max_le (count₁_le w) (count₂_le w)
  omega

theorem axis_used {i : Fin w.len} (hi : i ∈ w.active) : w.axis i ∈ used w :=
  mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩⟩

/-- The one-axis estimate for a term τ^(n+a) Δ^(b-n), using the pole
bound 2(n-b)-1 for its inverse Δ power. The case b ≥ n retains τ^(n+a). -/
theorem one_axis {n m a b : ℕ} {p : ℤ} (hm : m ≤ a + b)
    (hp : p ≤ (if b < n then 2 * ((n : ℤ) - b) - 1 else 0) - (n + a : ℤ)) :
    p + (if n > 0 then 1 else 0) ≤ ((n - min n m : ℕ) : ℤ) := by
  split_ifs at * <;> omega

variable {w} {k : ℕ}

/-- Contributions are indexed by the powers τ^(n+a) Δ^(b-n) on each
axis, where a+b ≥ m records the slow factors. -/
theorem supports_of_axes {p : Fin 3 → ℤ} (hk : (k : ℤ) ≤ ∑ j, p j)
    (hp : ∀ j, ∃ a b : ℕ, slow w j ≤ a + b ∧
      p j ≤ (if b < fast w j then 2 * ((fast w j : ℤ) - b) - 1 else 0) -
        ((fast w j : ℤ) + a)) : Supports w k := by
  have hw : (k : ℤ) + (used w).card ≤
      ↑(∑ j, (fast w j - min (fast w j) (slow w j))) := by
    refine le_trans (add_le_add_left hk _) ?_
    rw [show ((used w).card : ℤ) = ∑ _j ∈ used w, (1 : ℤ) by simp,
      used, sum_filter, ← sum_add_distrib, Nat.cast_sum]
    apply sum_le_sum
    intro j _
    obtain ⟨a,b,hm,hj⟩ := hp j
    exact one_axis hm hj
  exact_mod_cast hw

theorem Supports.weight_axes (h : Supports w k) : k + (used w).card ≤ weight w :=
  h.trans (axis_weight w)

theorem Supports.weight (h : Supports w k) (hk : 0 < k) : k + 1 ≤ weight w := by
  have hu : 0 < (used w).card := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #w.active by
      have := weight_reduction w
      have := h.weight_axes
      omega)
    exact card_pos.mpr ⟨_, axis_used w hi⟩
  exact (Nat.add_le_add_left hu k).trans h.weight_axes

theorem Supports.noGamma (h : Supports w k) (he : ReversalFirst.weight w = k + 1) : w.countγ = 0 := by
  have hc : (used w).card ≤ 1 := by
    have := h.weight_axes
    omega
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hmem,hne⟩ := mem_filter.mp hi
  obtain ⟨hi,hb⟩ := mem_inter.mp hmem
  exact hne (card_le_one.mp hc _ (axis_used w hi) _ (axis_used w ((before_iff w i).mp hb)))

section Product

variable (w : TraceIndex) {F : Type*} [CommRing F]

/-- Number of variables left after removing α, γ, and the pairs ξη. -/
def extraCount : ℕ :=
  w.degree + w.count₃ + w.count₄ + count₁ w + count₂ w +
    (countξ w - pairs w) + (countη w - pairs w)

def extra : Prop := extraCount w ≠ 0

def residual (x : Parameters F) :=
  x.δ ^ w.degree * x.u₃ ^ w.count₃ * x.u₄ ^ w.count₄ *
    x.u₁ ^ count₁ w * x.u₂ ^ count₂ w * x.ξ ^ (countξ w - pairs w) * x.η ^ (countη w - pairs w)

/-- An actual term of the matrix trace, with the chosen power of the slow
straight parameter. -/
def traceProduct (x : Parameters F) :=
  x.δ ^ w.degree * ∏ i, x.block (w.state i) (w.state (w.next i))

open CyclicAlgebra

private def entry (x : Parameters F) (i : Fin w.len) : F :=
  if i ∈ w.active then
    if i ∈ w.before then
      if w.axis i = w.axis (w.next i) then x.α else x.γ
    else if w.axis i = w.axis (w.next i) then x.u₁ else x.ξ
  else if i ∈ w.before then
    if w.axis i = w.axis (w.next i) then x.u₂ else x.η
  else if w.axis i = w.axis (w.next i) then x.u₃ else x.u₄

private theorem D_entry (a b : F) (i j : Axis) : D a b i j = if i = j then a else b := by
  fin_cases i <;> fin_cases j <;> simp [D, H]

private theorem block_entry (x : Parameters F) (i : Fin w.len) :
    x.block (w.state i) (w.state (w.next i)) = entry w x i := by
  by_cases ha : i ∈ w.active <;> by_cases hb : w.next i ∈ w.active <;>
    simp [Parameters.block, TraceIndex.state, entry, TraceIndex.before,
      beforeActive, ha, hb, D_entry]

theorem product_expansion (x : Parameters F) :
    traceProduct w x = x.δ ^ w.degree *
      (x.α ^ w.countα * x.γ ^ w.countγ * (x.u₁ ^ count₁ w * x.ξ ^ countξ w) *
        (x.u₂ ^ count₂ w * x.η ^ countη w * (x.u₃ ^ w.count₃ * x.u₄ ^ w.count₄))) := by
  simp only [traceProduct, block_entry, entry, prod_ite, filter_mem_eq_inter,
    filter_notMem_eq_sdiff, prod_const, univ_inter, ← compl_eq_univ_sdiff]
  have h₁ : w.activeᶜ ∩ w.before = w.before \ w.active := by
    rw [sdiff_eq_inter_compl, inter_comm]
  have h₂ : w.activeᶜ \ w.before = (w.active ∪ w.before)ᶜ := by
    rw [sdiff_eq_inter_compl, compl_union]
  rw [h₁, h₂]
  rfl

theorem traceProduct_eq (x : Parameters F) :
    traceProduct w x =
      residual w x * (x.α ^ w.countα * x.κ ^ pairs w * x.γ ^ w.countγ) := by
  have hx : x.ξ ^ countξ w = x.ξ ^ (countξ w - pairs w) * x.ξ ^ pairs w := by
    rw [← pow_add, pairs, Nat.sub_add_cancel (min_le_left _ _)]
  have hy : x.η ^ countη w = x.η ^ (countη w - pairs w) * x.η ^ pairs w := by
    rw [← pow_add, pairs, Nat.sub_add_cancel (min_le_right _ _)]
  rw [product_expansion, hx, hy, residual, Parameters.κ, mul_pow]
  ring

end Product

section Remainder

variable {F : Type*} [NormedField F]

private def Bounded (a : F) (n : ℕ) : Prop := ‖a‖ ≤ 1 ∧ (n ≠ 0 → ‖a‖ < 1)

private theorem Bounded.of_pow {a : F} (ha : ‖a‖ < 1) (n : ℕ) : Bounded (a ^ n) n := by
  unfold Bounded
  rw [norm_pow]
  exact ⟨pow_le_one₀ (norm_nonneg _) ha.le, pow_lt_one₀ (norm_nonneg _) ha⟩

private theorem Bounded.mul {a b : F} {n m : ℕ} (ha : Bounded a n) (hb : Bounded b m) :
    Bounded (a * b) (n + m) := by
  have h₁ := mul_le_of_le_one_right (norm_nonneg a) hb.1
  have h₂ := mul_le_of_le_one_left (norm_nonneg b) ha.1
  unfold Bounded
  rw [norm_mul]
  refine ⟨h₁.trans ha.1, fun h => ?_⟩
  by_cases hn : n = 0
  · exact h₂.trans_lt (hb.2 (by omega))
  · exact h₁.trans_lt (ha.2 hn)

theorem norm_residual (w : TraceIndex) {x : Parameters F} (hx : x.Small) :
    ‖residual w x‖ ≤ 1 ∧ (extra w → ‖residual w x‖ < 1) := by
  change Bounded (residual w x) (extraCount w)
  unfold residual extraCount
  repeat' first | apply Bounded.mul | apply Bounded.of_pow
  all_goals first
    | exact hx.delta
    | exact hx.u₁
    | exact hx.u₂
    | exact hx.u₃
    | exact hx.u₄
    | exact hx.xi
    | exact hx.eta

/-- A convergent series of grouped integral coefficients. At a removed
bidegree all terms still present must have an extra small factor. -/
def TraceRemainder (x : Parameters F) (k : ℕ) (removed : ℕ → ℕ → Prop) (r : F) : Prop :=
  ∃ (ι : Type) (f : ι → F), HasSum f r ∧ ∀ s, ∃ (w : TraceIndex) (c : F),
    f s = c * traceProduct w x ∧ ‖c‖ ≤ 1 ∧ Supports w k ∧
    (removed (w.countα + pairs w) w.countγ → extra w)

theorem TraceRemainder.remainder {x : Parameters F} {k : ℕ} {removed : ℕ → ℕ → Prop} {r : F}
    (h : TraceRemainder x k removed r) (hx : x.Small) (hk : 0 < k) :
    Leading.Remainder x.α x.κ x.γ (k + 1) removed r := by
  obtain ⟨ι, f, hf, hterms⟩ := h
  refine ⟨ι, f, hf, ?_⟩
  intro s
  obtain ⟨w, c, he, hc, hp, hs⟩ := hterms s
  have hcoeff : ‖c * residual w x‖ ≤ ‖residual w x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  obtain ⟨hr, hstrict⟩ := norm_residual w hx
  refine ⟨w.countα, pairs w, w.countγ, c * residual w x, ?_, hcoeff.trans hr,
    hp.weight hk, hp.noGamma, fun hrem => hcoeff.trans_lt (hstrict (hs hrem))⟩
  rw [he, traceProduct_eq, ← mul_assoc]

end Remainder

end Turns.ReversalFirst
