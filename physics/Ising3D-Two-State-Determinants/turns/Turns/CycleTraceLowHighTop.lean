import Turns.CycleTraceTop
import Turns.CycleTraceLowHigh

/-!
# Eighth pole from the two rooted words of pure weight ten

The differentiated axis contributes 252 − 2·70, the other visited axis
contributes 70. With the first axis fixed, the other axis has two choices.
-/

namespace Turns.Leading.High

open TraceWord Finset

variable {w : Rooted 9}

theorem Valid.pole_eq (hv : Valid w) : pole w.val = 8 := by
  have hh : pole w.val = ∑ j, (a w.val j - 1) := by
    simp [pole, poleBound, a_visits]
  rw [hh]
  rcases (valid_iff w).mp hv with rfl | rfl <;> decide +kernel

theorem Valid.kernel_eq (hv : Valid w) :
    (kernel ⟨9,w,0⟩).coeff (-9) = 7840 := by
  have ht := top_word w (by rw [hv.left 0]; rfl)
  rw [hv.pole_eq] at ht
  refine ht.trans ?_
  rcases (valid_iff w).mp hv with rfl | rfl <;> decide +kernel

theorem alt_ne : alt 1 ≠ alt 2 := by
  intro h
  have h' := congrFun (congrArg Subtype.val h) 1
  exact (by decide : (alt 1).val 1 ≠ (alt 2).val 1) h'

theorem sum_valid {M : Type*} [AddCommMonoid M] (f : Rooted 9 → M)
    (h : ∀ w, ¬ Valid w → f w = 0) :
    (∑ w, f w) = f (alt 1) + f (alt 2) := by
  classical
  rw [← sum_pair alt_ne]
  symm
  refine sum_subset (subset_univ _) ?_
  intro w _ hw
  apply h
  simpa [valid_iff] using hw

end Turns.Leading.High
