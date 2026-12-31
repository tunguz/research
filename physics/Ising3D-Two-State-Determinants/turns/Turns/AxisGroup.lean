import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FinCases
import Turns.AxisOrders

/-!
# Grouping the four multiplicities of a logarithm monomial

Reindex the multinomial expansion over its four exponents, discarding terms
of weight greater than the requested degree. Each remaining tuple belongs to
one and only one sorted representative. The sorting rule depends on which
axis signs coincide.
-/

namespace Turns.Axis

open Finset

private abbrev Rep := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

private def reps (b : Pattern) (n : ℕ) : Finset Rep :=
  (range (n/2+1)).sigma fun u =>
    (range ((if b = .uniform then min u (n/2-u) else n/2-u)+1)).sigma fun v =>
      (range (min v (n/2-u-v)+1)).sigma fun w => range ((n-2*(u+v+w))/3+1)

private def permuted (b : Pattern) (t : Rep) :=
  orders b t.1 t.2.1 t.2.2.1 t.2.2.2

private theorem mem_reps (b : Pattern) (n u v w h : ℕ) :
    (⟨u,v,w,h⟩ : Rep) ∈ reps b n ↔
    (b = .uniform → v ≤ u) ∧ w ≤ v ∧ 2*(u+v+w)+3*h ≤ n := by
  cases b <;> simp [reps] <;> omega

private theorem permuted_disjoint (b : Pattern) (n : ℕ) :
    (↑(reps b n) : Set Rep).PairwiseDisjoint (permuted b) := by
  rintro ⟨u,v,w,h⟩ ha ⟨u',v',w',h'⟩ hb hne
  obtain ⟨hu, hv, -⟩ := (mem_reps _ _ _ _ _ _).mp ha
  obtain ⟨hu', hv', -⟩ := (mem_reps _ _ _ _ _ _).mp hb
  apply disjoint_left.mpr
  rintro ⟨i,j,k,l⟩ h₁ h₂
  apply hne
  cases b <;> simp [permuted, orders] at hu hu' h₁ h₂ ⊢ <;> omega

private theorem mem_permuted_union (b : Pattern) (n i j k l : ℕ) :
    (i,j,k,l) ∈ (reps b n).biUnion (permuted b) ↔ 2*(i+j+k)+3*l ≤ n := by
  rw [mem_biUnion]
  constructor
  · rintro ⟨⟨u,v,w,h⟩, ha, ht⟩
    have hle := ((mem_reps _ _ _ _ _ _).mp ha).2.2
    cases b <;> simp [permuted, orders] at ht <;> omega
  · intro h
    cases b with
    | uniform =>
      rcases le_total j i with hji | hij
      · rcases le_total k j with hkj | hjk
        · refine ⟨⟨i,j,k,l⟩, ?_, ?_⟩ <;> simp [mem_reps, permuted, orders]
          omega
        · rcases le_total k i with hki | hik
          · refine ⟨⟨i,k,j,l⟩, ?_, ?_⟩ <;> simp [mem_reps, permuted, orders]
            omega
          · refine ⟨⟨k,i,j,l⟩, ?_, ?_⟩ <;> simp [mem_reps, permuted, orders]
            omega
      · rcases le_total k i with hki | hik
        · refine ⟨⟨j,i,k,l⟩, ?_, ?_⟩ <;> simp [mem_reps, permuted, orders]
          omega
        · rcases le_total k j with hkj | hjk
          · refine ⟨⟨j,k,i,l⟩, ?_, ?_⟩ <;> simp [mem_reps, permuted, orders]
            omega
          · refine ⟨⟨k,j,i,l⟩, ?_, ?_⟩ <;> simp [mem_reps, permuted, orders]
            omega
    | mixed =>
      rcases le_total k j with hkj | hjk
      · refine ⟨⟨i,j,k,l⟩, ?_, ?_⟩ <;> simp [mem_reps, permuted, orders]
        omega
      · refine ⟨⟨i,k,j,l⟩, ?_, ?_⟩ <;> simp [mem_reps, permuted, orders]
        omega

private abbrev Index := Σ _ : ℕ, Fin 4 → ℕ

private def source (n : ℕ) : Finset Index :=
  (range (n+1)).sigma fun m => piAntidiag (univ : Finset (Fin 4)) m

private def indices (n : ℕ) : Finset Index :=
  (source n).filter fun x => 2*(x.2 0 + x.2 1 + x.2 2) + 3*x.2 3 ≤ n

private theorem mem_indices (n m : ℕ) (f : Fin 4 → ℕ) :
    (⟨m,f⟩ : Index) ∈ indices n ↔
      f 0 + f 1 + f 2 + f 3 = m ∧ 2*(f 0 + f 1 + f 2) + 3*f 3 ≤ n := by
  simp [indices, source, mem_piAntidiag, Fin.sum_univ_four]
  omega

variable {K : Type*} [AddCommMonoid K]

private theorem sum_reindex (b : Pattern) (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → K) :
    (∑ x ∈ indices n, F (x.2 0) (x.2 1) (x.2 2) (x.2 3)) =
    ∑ t ∈ (reps b n).biUnion (permuted b), F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  refine sum_bij (fun x _ => (x.2 0,x.2 1,x.2 2,x.2 3)) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨m,f⟩ hf
    exact (mem_permuted_union _ _ _ _ _ _).mpr ((mem_indices _ _ _).mp hf).2
  · rintro ⟨m,f⟩ hf ⟨m',g⟩ hg he
    obtain ⟨hm,-⟩ := (mem_indices _ _ _).mp hf
    obtain ⟨hm',-⟩ := (mem_indices _ _ _).mp hg
    simp only [Prod.mk.injEq] at he
    have hfg : f = g := by
      funext i
      fin_cases i
      · exact he.1
      · exact he.2.1
      · exact he.2.2.1
      · exact he.2.2.2
    subst g
    rw [← hm, ← hm']
  · rintro ⟨i,j,k,l⟩ ht
    refine ⟨⟨i+j+k+l, ![i,j,k,l]⟩, (mem_indices _ _ _).mpr ⟨rfl, ?_⟩, rfl⟩
    exact (mem_permuted_union _ _ _ _ _ _).mp ht

/-- Reindex a four-letter multinomial sum by the exact sorted ranges in
`groupedLog`. Terms beyond the weight cutoff vanish by hypothesis. No symmetry
hypothesis on `F` is needed, because `distinctSum` retains each ordered term. -/
theorem sum_piAntidiag_grouped (b : Pattern) (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → K)
    (hz : ∀ u v w h, n < 2*(u+v+w)+3*h → F u v w h = 0) :
    (∑ m ∈ range (n+1), ∑ f ∈ piAntidiag (univ : Finset (Fin 4)) m,
      F (f 0) (f 1) (f 2) (f 3)) =
    ∑ u ∈ range (n/2+1),
    ∑ v ∈ range ((if b = .uniform then min u (n/2-u) else n/2-u)+1),
    ∑ w ∈ range (min v (n/2-u-v)+1),
    ∑ h ∈ range ((n-2*(u+v+w))/3+1), distinctSum b F u v w h := by
  trans ∑ x ∈ indices n, F (x.2 0) (x.2 1) (x.2 2) (x.2 3)
  · rw [sum_sigma']
    symm
    apply sum_filter_of_ne
    intro x _ hne
    exact le_of_not_gt (fun h => hne (hz _ _ _ _ h))
  rw [sum_reindex b, sum_biUnion (permuted_disjoint b n)]
  trans ∑ t ∈ reps b n, distinctSum b F t.1 t.2.1 t.2.2.1 t.2.2.2
  · apply sum_congr rfl
    rintro ⟨u,v,w,h⟩ ht
    obtain ⟨hu,hv,-⟩ := (mem_reps _ _ _ _ _ _).mp ht
    exact sum_orders b F u v w h hu hv
  · simp only [reps, sum_sigma]

end Turns.Axis

