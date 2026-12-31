import Turns.CycleRowSubValues

/-! # Distinctness of the interpolation nodes

A finite family of evaluations in the prime field separates the nodes
as polynomials. The evaluations serve only to establish distinctness.
-/

namespace Turns.CycleRow.Fast
open Residue (Var Poly)
open MvPolynomial (eval)

private def sample (u v r s : ZMod 3) : Var → ZMod 3
  | .a => u
  | .b => v
  | .x => r
  | .y => s
  | .c | .d => 0

private noncomputable def quadSignature (f : Poly) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (eval (sample 0 1 0 0) f, eval (sample 1 0 2 1) f, eval (sample 1 1 0 2) f)

private def quadTable : Fin 8 → ZMod 3 × ZMod 3 × ZMod 3 :=
  ![(0,1,1), (0,0,1), (1,0,1), (0,2,0), (0,0,0), (0,1,0), (0,1,2), (0,0,2)]

private theorem quadSignature_Q (i : Fin 8) : quadSignature (Q i) = quadTable i := by
  fin_cases i <;> simp [quadSignature, Q, sample, quadTable]
  decide +kernel

theorem Q_injective : Function.Injective Q := by
  have ht : ∀ i j : Fin 8, quadTable i = quadTable j → i = j := by decide +kernel
  intro i j h
  apply ht i j
  rw [← quadSignature_Q, ← quadSignature_Q, h]

private noncomputable def linearSignature (f : Poly) : ℕ :=
  (eval (sample 1 0 0 0) f).val + 2 * (eval (sample 0 1 0 0) f).val +
  4 * (eval (sample 0 0 1 0) f).val + 8 * (eval (sample 0 0 0 1) f).val

private theorem linearSignature_L (i : Fin 15) : linearSignature (L i) = i.val + 1 := by
  fin_cases i <;> simp [linearSignature, L, sample] <;> decide +kernel

theorem L_injective : Function.Injective L := by
  intro i j h
  have he := congrArg linearSignature h
  rw [linearSignature_L, linearSignature_L] at he
  exact Fin.ext (Nat.add_right_cancel he)

end Turns.CycleRow.Fast
