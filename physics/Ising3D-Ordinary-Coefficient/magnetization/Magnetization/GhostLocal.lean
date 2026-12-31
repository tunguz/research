import Magnetization.SpinGraph

/-!
# Agreement on components touching the ghost

A nonzero seed factor forces the two spins to disagree. A nonzero edge
factor propagates that disagreement. Thus only the opposite configuration
survives on a graph spanned by the seeds.
-/

namespace Magnetization.SpinGraph

open Ising3D Finset

variable {V : Type} [DecidableEq V]

private lemma opposite_of_ne {s t : Finset V} {i : V} (hi : spin s i ≠ spin t i) :
    spin t i = -spin s i := by
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ t <;> simp [spin, ha, hb] at hi ⊢

private lemma active_disagreement {s t : Finset V} {e : V × V} {K : ℝ}
    (hn : Real.exp (K * (pair s e + pair t e)) - 1 ≠ 0) :
    spin s e.1 ≠ spin t e.1 ↔ spin s e.2 ≠ spin t e.2 := by
  constructor
  · intro ha hb
    apply hn
    simp [pair, opposite_of_ne ha, hb]
  · intro hb ha
    apply hn
    simp [pair, opposite_of_ne hb, ha]

theorem ghost_local (E : Finset (V × V)) (K h : ℝ) (S B s t : Finset V)
    (hs : s ⊆ S) (ht : t ⊆ S) (F : Finset (V × V)) (hF : F ∈ clusters E S B) :
    ((∏ i ∈ B, (Real.exp (h * (spin s i - spin t i)) - 1)) *
        ∏ e ∈ F, (Real.exp (K * (pair s e + pair t e)) - 1)) =
      if t = S \ s then
        (∏ i ∈ B, (Real.exp (2 * h * spin s i) - 1)) * active (2 * K) s F
      else 0 := by
  classical
  obtain ⟨hEdges, hB, hspan⟩ := mem_filter.mp hF
  have endpoints (e : V × V) (he : e ∈ F) : e.1 ∈ S ∧ e.2 ∈ S :=
    (mem_filter.mp (mem_powerset.mp hEdges he)).2
  split
  · rename_i hc
    have ho (i : V) (hi : i ∈ S) : spin t i = -spin s i := by
      by_cases hx : i ∈ s <;> simp [spin, hc, hi, hx]
    unfold active
    refine congrArg₂ (· * ·) ?_ ?_
    · refine prod_congr rfl fun i hi => ?_
      rw [ho i (hB hi)]
      ring_nf
    · refine prod_congr rfl fun e he => ?_
      obtain ⟨hi, hj⟩ := endpoints e he
      unfold pair
      rw [ho _ hi, ho _ hj]
      ring_nf
  · rename_i hc
    by_contra hn
    obtain ⟨hb, he⟩ := mul_ne_zero_iff.mp hn
    let U := S.filter fun i => spin s i ≠ spin t i
    have hu : B ⊆ U := by
      intro i hi
      refine mem_filter.mpr ⟨hB hi, ?_⟩
      intro hagree
      exact (prod_ne_zero_iff.mp hb i hi) (by simp [hagree])
    have hall : S ⊆ U := by
      refine hspan U (filter_subset _ S) hu fun e h => ?_
      obtain ⟨hi, hj⟩ := endpoints e h
      simpa only [U, mem_filter, hi, hj, true_and] using
        (active_disagreement (s := s) (t := t) (e := e) (K := K) (prod_ne_zero_iff.mp he e h))
    apply hc
    ext i
    by_cases hi : i ∈ S
    · have hd := (mem_filter.mp (hall hi)).2
      by_cases ha : i ∈ s <;> by_cases hb' : i ∈ t <;> simp [spin, ha, hb', hi] at hd ⊢
    · have ht' : i ∉ t := fun h => hi (ht h)
      have hs' : i ∉ s := fun h => hi (hs h)
      simp only [mem_sdiff, hi, ht', hs']
      tauto

end Magnetization.SpinGraph
