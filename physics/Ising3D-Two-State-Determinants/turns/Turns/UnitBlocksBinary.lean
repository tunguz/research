import Turns.UnitBlocks
import Turns.LiftBinary

/-! # Evaluation of the independent turns at a packed binary point -/

noncomputable section
namespace Turns.Unit

open Walk

private def stateNo (i : State) : Fin 12 :=
  ⟨2 * encode i.1 + i.2.val, by unfold encode; split <;> omega⟩

private def readState (r : Fin 12) : State :=
  (decode (r.val / 2) (by omega), ⟨r.val % 2, by omega⟩)

/-- The coordinate change between walk states and binary matrix indices. -/
def states : State ≃ Fin 12 where
  toFun := stateNo
  invFun := readState
  left_inv := by intro i; decide +revert
  right_inv := by intro i; decide +revert

theorem state_direction (i : State) :
    Binary.direction ((states i).val / 2) = step i.1 := by
  funext d
  decide +revert

private theorem axis_eq (i k : State) :
    (states i).val / 2 / 2 = (states k).val / 2 / 2 ↔ i.1 = k.1 ∨ rev i.1 = k.1 := by
  decide +revert

private theorem index_eq (i k : State) (h : i.1 ≠ k.1) (h' : rev i.1 ≠ k.1) :
    (index i k).val / 4 =
        4 * ((states i).val / 2) + (if (states k).val / 2 < (states i).val / 2 then
          (states k).val / 2 else (states k).val / 2 - 2) ∧
      (index i k).val % 4 = 2 * ((states i).val % 2) + (states k).val % 2 := by
  decide +revert

theorem edge_eq (block : ℕ → ℕ) (i k : State) :
    (if Binary.Packed.edge block (states i).val (states k).val then 1 else 0) =
      blocks (Lift.seed block) i.1 k.1 i.2 k.2 := by
  simp only [Binary.Packed.edge, axis_eq, blocks, rule]
  by_cases hi : i.1 = k.1
  · have h : (states i).val = (states k).val ↔ i.2 = k.2 := by
      rw [← Fin.ext_iff, states.injective.eq_iff, Prod.ext_iff, hi, and_iff_right rfl]
    simp [hi, Matrix.one_apply, h]
  by_cases hk : rev i.1 = k.1
  · have h : (states i).val ≠ (states k).val :=
      fun e => hi (congrArg Prod.fst (states.injective (Fin.ext e)))
    simp [hi, hk, h]
  · obtain ⟨hp, he⟩ := index_eq i k hi hk
    simp [hi, hk, Lift.seed, Binary.bit, hp, he]

theorem symbol_eq (block : ℕ → ℕ) :
    (Binary.symbol block).submatrix states states = symbol (blocks (Lift.seed block)) := by
  apply Matrix.ext
  intro i k
  simp only [Binary.symbol, symbol, Matrix.submatrix_apply, Matrix.of_apply, state_direction,
    edge_eq]

theorem symbol_pow_eq (block : ℕ → ℕ) (n : ℕ) :
    (Binary.symbol block ^ n).submatrix states states =
      symbol (blocks (Lift.seed block)) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
  | succ n ih => rw [pow_succ, pow_succ, ← Matrix.submatrix_mul_equiv _ _ _ states, ih, symbol_eq]

theorem states_a (j : Fin 96) :
    states (a j) = ⟨2 * (j.val / 16) + j.val / 2 % 2, by omega⟩ := by
  decide +revert

theorem states_b (j : Fin 96) :
    states (b j) = ⟨2 * Binary.Packed.dest (j.val / 4) + j.val % 2,
      by unfold Binary.Packed.dest; split <;> omega⟩ := by
  decide +revert

/-- The binary Jacobian reads precisely the Laurent coefficient opposite to
the step of the source state of variable `j`. -/
theorem entry_eq (block : ℕ → ℕ) (i : ℕ) (j : Fin 96) :
    Binary.entry block i j =
      ((symbol (blocks (Lift.seed block)) ^ (2 * i + 3)) (b j) (a j)).coeff (-step (a j).1) := by
  have hstep : Binary.direction (j.val / 16) = step (a j).1 := by
    funext d
    decide +revert
  rw [← symbol_pow_eq, Matrix.submatrix_apply, states_a, states_b, ← hstep]
  rfl

end Turns.Unit
