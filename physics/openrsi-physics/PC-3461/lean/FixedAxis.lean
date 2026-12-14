import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/- At fixed axis data the shooting alternatives are assumed open.
The rightmost solution of each order suffices for strict selection. -/
open Set
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Axis

structure Data (a b : ℝ) (S : ℕ → ℝ → Prop) (L H : ℕ → Set ℝ) : Prop where
  nonempty : a < b
  low : ∀ n, IsOpen (L n)
  high : ∀ n, IsOpen (H n)
  left : ∀ n, a ∈ L n
  right : ∀ n, b ∈ H n
  apart : ∀ n, ∀ x ∈ Icc a b, x ∈ L n → x ∉ H n
  solution : ∀ n, ∀ x ∈ Icc a b, S n x ↔ x ∉ L n ∪ H n
  advance : ∀ n, ∀ x ∈ Icc a b, S n x → x ∈ L (n+1)

variable {a b : ℝ} {S : ℕ → ℝ → Prop} {L H : ℕ → Set ℝ}

/-- Starting anywhere in the lower alternative, an order-n solution occurs
strictly to its right and strictly below the upper endpoint. -/
theorem crossing (D : Data a b S L H) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc a b) (hl : x ∈ L n) : ∃ y ∈ Ioo x b, S n y := by
  have sub : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  have miss : ¬ Icc x b ⊆ L n ∪ H n := by
    intro h
    obtain ⟨z,hz,hzl,hzh⟩ := isPreconnected_Icc _ _ (D.low n) (D.high n) h
      ⟨x, left_mem_Icc.mpr hx.2, hl⟩ ⟨b, right_mem_Icc.mpr hx.2, D.right n⟩
    exact D.apart n z (sub hz) hzl hzh
  obtain ⟨y,hy,hm⟩ := Set.not_subset.mp miss
  refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩,
    (D.solution n y (sub hy)).mpr hm⟩
  · intro eq
    exact hm (Or.inl (eq ▸ hl))
  · intro eq
    exact hm (Or.inr (eq.symm ▸ D.right n))

/-- Each order admits a greatest solution on the given closed interval. -/
theorem greatest (D : Data a b S L H) (n : ℕ) :
    ∃ x, IsGreatest {y ∈ Icc a b | S n y} x := by
  have hc : IsCompact {y ∈ Icc a b | S n y} := by
    have eq : {y ∈ Icc a b | S n y} = Icc a b \ (L n ∪ H n) := by
      ext y
      exact and_congr_right (D.solution n y)
    rw [eq]
    exact isCompact_Icc.diff ((D.low n).union (D.high n))
  obtain ⟨y,hy,hs⟩ := crossing D n (left_mem_Icc.mpr D.nonempty.le) (D.left n)
  exact hc.exists_isGreatest ⟨y,Ioo_subset_Icc_self hy,hs⟩

/-- All rightmost solutions form a strictly increasing sequence. -/
theorem selection (D : Data a b S L H) :
    ∃ K : ℕ → ℝ, StrictMono K ∧ ∀ n, K n ∈ Ioo a b ∧ S n (K n) ∧
      ∀ y ∈ Icc a b, S n y → y ≤ K n := by
  obtain ⟨K,hK⟩ := Classical.axiomOfChoice (greatest D)
  refine ⟨K, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro n
    have hx := (hK n).1
    obtain ⟨y,hy,hs⟩ := crossing D (n+1) hx.1 (D.advance n _ hx.1 hx.2)
    exact lt_of_lt_of_le hy.1 ((hK (n+1)).2
      ⟨⟨hx.1.1.trans hy.1.le, hy.2.le⟩, hs⟩)
  · intro n
    have hx := (hK n).1
    have hm := (D.solution n _ hx.1).mp hx.2
    refine ⟨⟨lt_of_le_of_ne hx.1.1 ?_, lt_of_le_of_ne hx.1.2 ?_⟩,
      hx.2, fun y hy hs => (hK n).2 ⟨hy,hs⟩⟩
    · intro eq
      exact hm (Or.inl (eq ▸ D.left n))
    · intro eq
      exact hm (Or.inr (eq.symm ▸ D.right n))

#print axioms crossing
#print axioms greatest
#print axioms selection
end PC3461.Projection.Axis
