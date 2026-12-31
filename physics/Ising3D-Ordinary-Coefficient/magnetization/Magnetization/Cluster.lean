import Magnetization.SpinGraph

/-!
# Expanding the components meeting a seed set

Given a subset of the bonds, its vertices reachable from `B` form the
least set containing `B` that no selected bond crosses. The bonds within
this set must span it from the seeds. Outside, all bonds remain free.
-/

namespace Magnetization.SpinGraph

open Finset Classical

variable {V : Type} [DecidableEq V]

private def closedOn (X : Finset (V × V)) (U : Finset V) : Prop :=
  ∀ e ∈ X, e.1 ∈ U ↔ e.2 ∈ U

private noncomputable def reached (A B : Finset V) (X : Finset (V × V)) : Finset V :=
  A.filter fun v => ∀ U : Finset V, B ⊆ U → closedOn X U → v ∈ U

variable {A B S : Finset V} {E X F G : Finset (V × V)}

private theorem reached_closed (hX : X ⊆ edges E A) :
    closedOn X (reached A B X) := by
  intro e he
  obtain ⟨_, h₁, h₂⟩ := mem_filter.mp (hX he)
  simp only [reached, mem_filter, h₁, h₂, true_and]
  exact ⟨fun h U hb hc => (hc e he).mp (h U hb hc),
    fun h U hb hc => (hc e he).mpr (h U hb hc)⟩

omit [DecidableEq V] in
private theorem reached_subset (A B : Finset V) (X : Finset (V × V)) :
    reached A B X ⊆ A := filter_subset _ _

omit [DecidableEq V] in
private theorem seed_subset (hB : B ⊆ A) (X : Finset (V × V)) :
    B ⊆ reached A B X := by
  intro v hv
  exact mem_filter.mpr ⟨hB hv, fun _ hb _ => hb hv⟩

omit [DecidableEq V] in
private theorem reached_min (h : B ⊆ S) (hc : closedOn X S) : reached A B X ⊆ S :=
  fun _ hv => (mem_filter.mp hv).2 S h hc

private theorem split_bonds (hB : B ⊆ A) (hX : X ⊆ edges E A) (hs : reached A B X = S) :
    X.filter (fun e => e.1 ∈ S) ∈ clusters E S B ∧
      X.filter (fun e => e.1 ∉ S) ⊆ edges E (A \ S) := by
  subst S
  have hc := reached_closed (B := B) hX
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, seed_subset hB X, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨he, h₁⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp (hX he)).1, h₁, (hc e he).mp h₁⟩
  · intro U hU hb h
    apply reached_min hb
    intro e he
    by_cases h₁ : e.1 ∈ reached A B X
    · exact h e (mem_filter.mpr ⟨he, h₁⟩)
    · exact iff_of_false (fun h => h₁ (hU h)) (fun h => h₁ ((hc e he).mpr (hU h)))
  · intro e he
    obtain ⟨he, h₁⟩ := mem_filter.mp he
    obtain ⟨he', hv, hw⟩ := mem_filter.mp (hX he)
    exact mem_filter.mpr ⟨he', mem_sdiff.mpr ⟨hv, h₁⟩,
      mem_sdiff.mpr ⟨hw, fun h => h₁ ((hc e he).mpr h)⟩⟩

private theorem join_bonds (hS : S ⊆ A) (hF : F ∈ clusters E S B)
    (hG : G ⊆ edges E (A \ S)) :
    F ∪ G ⊆ edges E A ∧ reached A B (F ∪ G) = S := by
  obtain ⟨hf, hb, hs⟩ := mem_filter.mp hF
  have hf' := mem_powerset.mp hf
  have hall : F ∪ G ⊆ edges E A := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨h, hx, hy⟩ := mem_filter.mp (hf' he)
      exact mem_filter.mpr ⟨h, hS hx, hS hy⟩
    · obtain ⟨h, hx, hy⟩ := mem_filter.mp (hG he)
      exact mem_filter.mpr ⟨h, sdiff_subset hx, sdiff_subset hy⟩
  have hsub : reached A B (F ∪ G) ⊆ S := by
    apply reached_min hb
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨_, hx, hy⟩ := mem_filter.mp (hf' he)
      exact iff_of_true hx hy
    · obtain ⟨_, hx, hy⟩ := mem_filter.mp (hG he)
      exact iff_of_false (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  exact ⟨hall, Subset.antisymm hsub
    (hs _ hsub (seed_subset (Subset.trans hb hS) _)
      (fun e he => reached_closed hall e (mem_union_left _ he)))⟩

private theorem recover_bonds (hF : F ∈ clusters E S B) (hG : G ⊆ edges E (A \ S)) :
    ((F ∪ G).filter (fun e => e.1 ∈ S), (F ∪ G).filter (fun e => e.1 ∉ S)) = (F, G) := by
  have hf : ∀ e ∈ F, e.1 ∈ S := fun _ he =>
    (mem_filter.mp (mem_powerset.mp (mem_filter.mp hF).1 he)).2.1
  have hg : ∀ e ∈ G, e.1 ∉ S := fun _ he =>
    (mem_sdiff.mp (mem_filter.mp (hG he)).2.1).2
  ext e <;> simp only [mem_filter, mem_union] <;> grind

/-- Expand just the selected components intersecting `B`. The exterior
keeps its original product. This also holds when the seed set is empty. -/
theorem cluster_expansion (E : Finset (V × V)) (A B : Finset V) (hB : B ⊆ A)
    (f : V × V → ℝ) :
    (∏ e ∈ edges E A, (1 + f e)) =
      ∑ S ∈ A.powerset, (∑ F ∈ clusters E S B, ∏ e ∈ F, f e) *
        ∏ e ∈ edges E (A \ S), (1 + f e) := by
  have hm : ∀ X ∈ (edges E A).powerset, reached A B X ∈ A.powerset :=
    fun X _ => mem_powerset.mpr (reached_subset A B X)
  rw [prod_one_add, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_one_add, sum_mul_sum, ← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2)
    (fun X _ => (X.filter (fun e => e.1 ∈ S), X.filter (fun e => e.1 ∉ S))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hF, hG⟩ := mem_product.mp hp
    obtain ⟨hall, he⟩ := join_bonds (mem_powerset.mp hS) hF (mem_powerset.mp hG)
    exact mem_filter.mpr ⟨mem_powerset.mpr hall, he⟩
  · intro X hX
    obtain ⟨hx, he⟩ := mem_filter.mp hX
    obtain ⟨hf, hg⟩ := split_bonds hB (mem_powerset.mp hx) he
    exact mem_product.mpr ⟨hf, mem_powerset.mpr hg⟩
  · intro p hp
    obtain ⟨hF, hG⟩ := mem_product.mp hp
    exact recover_bonds hF (mem_powerset.mp hG)
  · intro X _
    exact filter_union_filter_not_eq _ _
  · intro p hp
    obtain ⟨hF, hG⟩ := mem_product.mp hp
    apply Eq.symm
    apply prod_union
    apply disjoint_left.mpr
    intro e heF heG
    have h : e.1 ∈ S := (mem_filter.mp (mem_powerset.mp (mem_filter.mp hF).1 heF)).2.1
    exact (mem_sdiff.mp (mem_filter.mp (mem_powerset.mp hG heG)).2.1).2 h

end Magnetization.SpinGraph
