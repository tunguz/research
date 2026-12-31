import Turns.CycleTraceLowBridge

/-! # Active-axis counts and exact support conditions at minimum weight -/

namespace Turns.Leading.Low

open Finset TraceWord

variable {n k : ℕ} {w : Word n}

theorem no_extra_of_isolated (h : ∀ i, i ∈ active w ∨ i+1 ∈ active w) :
    ¬ (mkIndex w 0).extra := by
  have he : ∀ (u : TraceIndex), u.degree = 0 → (∀ i, i ∈ u.active ∨ u.next i ∈ u.active) →
      ¬ u.extra := by
    intro u hd hi
    have huu : (u.active ∪ u.before)ᶜ = ∅ := by
      ext i
      simp [TraceIndex.before, beforeActive]
      exact fun hn => (hi i).resolve_left hn
    simp [TraceIndex.extra, hd, TraceIndex.count₃, TraceIndex.count₄, huu]
  exact he _ rfl h

theorem Valid.no_extra (hv : Valid k w) : ¬ (mkIndex w 0).extra :=
  no_extra_of_isolated hv.2.2.2

theorem Valid.zero_of_active (hv : Valid k w) {i : Fin (n+1)} (hi : i ∈ active w) :
    w i = .inl 0 := by
  rcases hv.2.2.1 i with he | ⟨_,he,_⟩
  · exact he
  · simp [mem_active, he] at hi

theorem Valid.a_zero (hv : Valid k w) : a w 0 = k+1 := by
  rw [a, ← hv.2.1]
  congr 1
  ext i
  rw [mem_filter, and_iff_right (mem_univ _)]
  exact ⟨fun h => by simp [mem_active, h], hv.zero_of_active⟩

theorem Valid.a_ne (hv : Valid k w) {j : Fin 3} (hj : j ≠ 0) : a w j = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (mem_filter.mp hi).2
  have hz := hv.zero_of_active (i := i) (by simp [mem_active, h])
  exact hj (Sum.inl.inj (h.symm.trans hz))

theorem Valid.b_zero (hv : Valid k w) : b w 0 = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (mem_filter.mp hi).2
  rcases hv.2.2.1 i with he | ⟨j,he,hj⟩
  · simp [he] at h
  · exact hj (Sum.inr.inj (he.symm.trans h))

theorem Valid.pole_eq (hv : Valid k w) :
    poleBound (activeWord (active w) (axis ∘ w)) = k := by
  have hf (i : Fin (active w).card) : activeWord (active w) (axis ∘ w) i = 0 := by
    rw [activeWord, Function.comp_apply, hv.zero_of_active ((active w).equivFin.symm i).property]
    rfl
  have hu : usedAxes (activeWord (active w) (axis ∘ w)) = {0} := by
    ext j
    rw [mem_usedAxes, mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      exact hf i
    · rintro rfl
      exact ⟨⟨0, by rw [hv.2.1]; omega⟩, hf _⟩
  have hw := weight_eq (activeWord (active w) (axis ∘ w))
  rw [hu, card_singleton] at hw
  exact Nat.add_right_cancel (hw.trans hv.2.1)

end Turns.Leading.Low
