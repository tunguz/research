import Turns.ReversalMomentExactCheck
import Turns.ReversalMomentExactCode

/-!
# Exact table comparison for the seven residual rows
-/

namespace Turns.ReversalMoment.Exact

def safe (t : Sparse.Term) : Bool :=
  2*t.1 .a + t.1 .x + 2*t.1 .y + 2*t.1 .z ≤ 17 && t.1 .d == 0 && t.1 .H == 0

def norm (p : Sparse.Poly) : ℤ := (p.map fun t => |t.2|).sum

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem table : ∀ n ∈ orders, (L n).all safe = true ∧
    |(2:ℤ)^n| * norm (L n) ≤ 2^70 ∧
    run radix (radix^18) (radix^162) n = 2^n * pack (L n) := by
  have h : orders.all (fun n => (L n).all safe &&
      decide (|(2:ℤ)^n| * norm (L n) ≤ 2^70) &&
      (run radix (radix^18) (radix^162) n == 2^n * pack (L n))) = true := by decide +kernel
  intro n hn
  have hn' := List.all_eq_true.mp h n hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn'
  exact ⟨hn'.1.1, hn'.1.2, beq_iff_eq.mp hn'.2⟩

end Turns.ReversalMoment.Exact
