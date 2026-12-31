import Ising.Shared.Lattice.Currents.SwitchingLemma

/-! Extension by zero preserves current weights, source sets and traced graphs. -/

namespace Magnetization.RC

open Ising3D Finset

variable {V : Type} [DecidableEq V] {A B E : Finset (Sym2 V)}

/-- Inclusion of two finite edge sets. -/
def edgeIn (h : A ⊆ E) : A ↪ E where
  toFun e := ⟨e.val, h e.property⟩
  inj' _ _ h := Subtype.ext (congrArg (fun e : E => e.val) h)

/-- Pad a subgraph current by zeros on all edges not present in the subgraph. -/
def pad (A E : Finset (Sym2 V)) (n : A → ℕ) : E → ℕ :=
  fun e => if h : e.val ∈ A then n ⟨e.val, h⟩ else 0

theorem pad_apply (h : A ⊆ E) (n : A → ℕ) (e : A) :
    pad A E n (edgeIn h e) = n e := by
  unfold pad
  rw [dite_eq_left (show (edgeIn h e).val ∈ A from e.property)]
  rfl

theorem pad_zero (n : A → ℕ) (e : E) (h : e.val ∉ A) :
    pad A E n e = 0 := by
  simp [pad, h]

private theorem pad_off (h : A ⊆ E) (n : A → ℕ) (e : E)
    (he : e ∉ Set.range (edgeIn h)) : pad A E n e = 0 :=
  pad_zero n e fun ha => he ⟨⟨e.val, ha⟩, rfl⟩

theorem pad_weight (h : A ⊆ E) (J : Sym2 V → ℝ) (n : A → ℕ) :
    currentWeight E J (pad A E n) = currentWeight A J n := by
  symm
  exact Fintype.prod_of_injective _ (edgeIn h).injective _ _
    (fun e he => by simp [pad_off h n e he])
    (fun e => by rw [pad_apply h]; rfl)

theorem pad_sources (h : A ⊆ E) (n : A → ℕ) :
    currentSources E (pad A E n) = currentSources A n := by
  ext x
  simp only [currentSources, Set.mem_ofPred_eq]
  apply iff_of_eq
  apply congrArg Odd
  symm
  exact Fintype.sum_of_injective _ (edgeIn h).injective _ _
    (fun e he => by simp [Set.indicator_apply, pad_off h n e he])
    (fun e => by simp only [Set.indicator_apply, Set.mem_ofPred_eq, pad_apply h]; rfl)

theorem pad_graph (h : A ⊆ E) (n : A → ℕ) :
    currentGraph E (pad A E n) = currentGraph A n := by
  unfold currentGraph
  congr 1
  ext e
  constructor
  · rintro ⟨he, hp⟩
    by_cases ha : e ∈ A
    · exact ⟨ha, by simpa [pad, ha] using hp⟩
    · simp [pad, ha] at hp
  · rintro ⟨ha, hp⟩
    exact ⟨h ha, by simpa [pad, ha] using hp⟩

theorem pad_weight_add (ha : A ⊆ E) (hb : B ⊆ E) (hd : Disjoint A B)
    (J : Sym2 V → ℝ) (n : A → ℕ) (m : B → ℕ) :
    currentWeight E J (pad A E n + pad B E m) = currentWeight A J n * currentWeight B J m := by
  rw [← pad_weight ha, ← pad_weight hb]
  unfold currentWeight
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : e.val ∈ A
  · simp [pad_zero m e (disjoint_left.mp hd he)]
  · simp [pad_zero n e he]

omit [DecidableEq V] in
theorem sources_supported {P : V → Prop} (n : A → ℕ)
    (hA : ∀ e ∈ A, ∀ x ∈ e, P x) {x : V} (hx : x ∈ currentSources A n) : P x := by
  by_contra hn
  have hzero : (∑ e : A, Set.indicator {e : A | x ∈ (e : Sym2 V)} n e) = 0 :=
    sum_eq_zero fun e _ => Set.indicator_of_notMem (s := {e : A | x ∈ (e : Sym2 V)})
      (fun he => hn (hA _ e.property _ he)) _
  simp only [currentSources, Set.mem_ofPred_eq, hzero] at hx
  simp at hx

omit [DecidableEq V] in
theorem graph_add (E : Finset (Sym2 V)) (n m : E → ℕ) :
    currentGraph E (n + m) = currentGraph E n ⊔ currentGraph E m := by
  ext x y
  simp only [currentGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    Pi.add_apply, Nat.add_pos_iff_pos_or_pos, SimpleGraph.sup_adj, exists_or, or_and_right]

end Magnetization.RC
