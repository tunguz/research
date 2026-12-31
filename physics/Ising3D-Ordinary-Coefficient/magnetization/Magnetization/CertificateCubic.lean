import Ising.Shared.Foundations.PressureSeries
import Magnetization.CertificateGas

/-!
# The cubic lattice as the graph of the plus-boundary gas

The upstream lattice stores each bond at its lower endpoint, oriented in a
positive coordinate direction. The gas uses unordered edges of an induced
simple graph. The two representations agree on every finite vertex set.
-/

namespace Magnetization.Certificate.Inner

open Ising3D Magnetization.Certificate.Outer Finset

noncomputable section

/-- The nearest-neighbour graph of the simple cubic lattice. -/
def cubic : SimpleGraph Site where
  Adj x y := ∃ i : Fin 3, x + unitVec i = y ∨ y + unitVec i = x
  symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩
  loopless := by
    constructor
    rintro x ⟨i, h⟩
    have he : x + unitVec i = x := h.elim id id
    have := congrFun he i
    simp [unitVec] at this

instance : DecidableRel cubic.Adj := fun x y ↦ by
  change Decidable (∃ i : Fin 3, x + unitVec i = y ∨ y + unitVec i = x)
  infer_instance

theorem cubic_adj {x y : Site} :
    cubic.Adj x y ↔ ∃ i : Fin 3, x + unitVec i = y ∨ y + unitVec i = x := Iff.rfl

theorem cubic_degree (A : Finset Site) (x : Site) (_ : x ∈ A) :
    (nbr cubic A x).card ≤ 6 := by
  let step (p : Fin 3 × Bool) := if p.2 then x + unitVec p.1 else x - unitVec p.1
  have hs : nbr cubic A x ⊆ univ.image step := by
    intro y hy
    obtain ⟨i, h | h⟩ := cubic_adj.mp (mem_filter.mp hy).2
    · exact mem_image.mpr ⟨(i, true), mem_univ _, h⟩
    · exact mem_image.mpr ⟨(i, false), mem_univ _, (eq_sub_iff_add_eq.mpr h).symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

/-- No bond is counted twice in the positive coordinate convention. -/
theorem cubic_edges (T : Finset Site) : edgeCount cubic T = (bonds T).card := by
  let p (b : Site × Fin 3) (hb : b ∈ bonds T) : Sym2 (↥T) :=
    s(⟨b.1, (mem_product.mp (mem_filter.mp hb).1).1⟩,
      ⟨b.1 + unitVec b.2, (mem_filter.mp hb).2⟩)
  symm
  refine card_bij p ?_ ?_ ?_
  · rintro ⟨x, i⟩ hb
    unfold p
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨i, Or.inl rfl⟩
  · rintro ⟨x, i⟩ hb ⟨y, j⟩ hc h
    unfold p at h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have hxy : x = y := congrArg Subtype.val h₁
      have hu : x + unitVec i = y + unitVec j := congrArg Subtype.val h₂
      rw [hxy] at hu
      apply Prod.ext hxy
      have h' := congrFun (add_left_cancel hu) i
      by_contra hij
      change i ≠ j at hij
      simp [unitVec, hij] at h'
    · have hxy : x = y + unitVec j := congrArg Subtype.val h₁
      have hyx : x + unitVec i = y := congrArg Subtype.val h₂
      rw [hxy] at hyx
      have h' := congrFun hyx i
      by_cases hij : i = j <;> simp [unitVec, hij] at h'
      omega
  · intro e
    refine Sym2.inductionOn e ?_
    intro x y he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    obtain ⟨i, h | h⟩ := cubic_adj.mp (show cubic.Adj x.val y.val from he)
    · have hb : (x.val, i) ∈ bonds T :=
        mem_filter.mpr ⟨mem_product.mpr ⟨x.property, mem_univ _⟩, h.symm ▸ y.property⟩
      exact ⟨(x.val, i), hb, Sym2.eq_iff.mpr (.inl ⟨rfl, Subtype.ext h⟩)⟩
    · have hb : (y.val, i) ∈ bonds T :=
        mem_filter.mpr ⟨mem_product.mpr ⟨y.property, mem_univ _⟩, h.symm ▸ x.property⟩
      exact ⟨(y.val, i), hb, Sym2.eq_iff.mpr (.inr ⟨rfl, Subtype.ext h⟩)⟩

end

end Magnetization.Certificate.Inner
