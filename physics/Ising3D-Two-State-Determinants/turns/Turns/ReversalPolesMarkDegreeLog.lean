import Turns.ReversalPolesMarkDegree

/-! # Stability of logarithms after removing the active inverse error

The base of the logarithm agrees with one modulo parameter degree one
after subtracting the error z. Every omitted power then lies in the
parameter-degree ideal, before applying any moment.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection
open Finset

variable {K : Type*} [CommRing K] {N n : ℕ}

theorem logSum_tail (f : Rep K) (weights : ℕ → K) (h : N ≤ n)
    (hf : f - 1 ∈ high K 1) :
    logSum n weights f - logSum N weights f ∈ high K N := by
  rw [logSum,logSum,← sum_sdiff_eq_sub (range_mono h)]
  refine Ideal.sum_mem _ fun j hj => ?_
  have hN : N ≤ j := Nat.le_of_not_gt (fun h => (mem_sdiff.mp hj).2 (mem_range.mpr h))
  apply Ideal.mul_mem_left
  exact high_mem.mpr fun u hu => high_mem.mp (high_pow hf j) u (hu.trans_le hN)

theorem logSum_stable (d : Data K) (weights : ℕ → K) (z : Rep K) (h : N ≤ n)
    (hz : d.determinant n - z - 1 ∈ high K 1) :
    logSum n weights (d.determinant n - z) - logSum N weights (d.determinant N - z) ∈
      high K N := by
  have he := (high K N).add_mem (logSum_tail _ weights h hz)
    (logSum_diff_truncate d N weights z h)
  rwa [sub_add_sub_cancel] at he

end Turns.Reversal.Straight.Mark.Projection
