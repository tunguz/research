import Turns.ReversalFiniteTarget

/-! # Splitting a secondary certificate into independent product buckets -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary

open Conv

def partition (n : ℕ) (e : Equation) : Pieces n :=
  ⟨e.w, byBucket n e.a, byBucket n e.b⟩

theorem partition_ok {n : ℕ} [NeZero n] (E : List Equation)
    (h : ∀ s, check (part (E.map (partition n)) s) = true) :
    (E.map fun e => e.left * e.right).sum = 0 := by
  have hh := parts_zero _ h
  simpa only [List.map_map, Function.comp_def, Pieces.left, Pieces.right, partition,
    byBucket_value, Equation.left, Equation.right] using hh

end Turns.Reversal.Poles.Secondary
