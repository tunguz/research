import Turns.Walk

/-! # Simultaneous transposition of the transition matrices

The diagonal monomial matrix is fixed by transposition. Cyclicity of
the trace of a power moves it back to the left. This argument applies
over any commutative ring and requires no determinant divisions.
-/
noncomputable section
namespace Turns.Reversal
open Matrix Walk

variable {R : Type*} [CommRing R]

private def phaseDiag : Matrix State State (Laurent R) :=
  diagonal (fun i : State => AddMonoidAlgebra.single (step i.1) (1 : R))

private def phasesRemoved (T : Blocks R) : Matrix State State (Laurent R) :=
  Matrix.of fun i j => AddMonoidAlgebra.single 0 (T i.1 j.1 i.2 j.2)

private theorem factor_symbol (T : Blocks R) :
    symbol T = phaseDiag * phasesRemoved T := by
  ext i j : 1
  simp [symbol, phaseDiag, phasesRemoved, diagonal_mul, AddMonoidAlgebra.single_mul_single]

private theorem reversal_symm (u v : Ray) : rev u = v ↔ rev v = u := by
  have h (w : Ray) : rev (rev w) = w := by simp [rev]
  exact ⟨fun e => e ▸ h u, fun e => e ▸ h v⟩

/-- Simultaneous transposition preserves all closed walk moments. -/
theorem moment_transpose (A B C : Mat R) (n : ℕ) :
    moment (rule Aᵀ Cᵀ (fun _ _ => Bᵀ)) n = moment (rule A C (fun _ _ => B)) n := by
  have h : phasesRemoved (rule Aᵀ Cᵀ (fun _ _ => Bᵀ)) =
      (phasesRemoved (rule A C (fun _ _ => B)))ᵀ := by
    ext i j : 1
    simp only [phasesRemoved, rule, Matrix.of_apply, transpose_apply,
      eq_comm (a := i.1) (b := j.1), reversal_symm i.1 j.1]
    split_ifs <;> rfl
  rw [moment, moment, factor_symbol, factor_symbol, h, trace_mul_pow_comm,
    ← trace_transpose, transpose_pow, transpose_mul, transpose_transpose]
  simp [phaseDiag]

end Turns.Reversal
