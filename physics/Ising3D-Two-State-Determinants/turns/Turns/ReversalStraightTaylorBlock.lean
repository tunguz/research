import Turns.ReversalStraightTaylorCanon

/-! # Splitting the moment degree among the three axes -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset

def block (r : ℕ) : Finset Extra :=
  (Iic (fun _ : Fin 3 => r)).filter fun a => ∑ j, a j = r

theorem mem_block (r : ℕ) (a : Extra) : a ∈ block r ↔ ∑ j, a j = r := by
  rw [block, mem_filter, mem_Iic]
  refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
  rw [← h]
  exact single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)

end Turns.Reversal.Straight.Infinity.Jet
