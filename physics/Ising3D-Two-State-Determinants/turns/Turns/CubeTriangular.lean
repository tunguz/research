import Turns.CubeIsing
import Turns.CyclicWalk

/-!
# Removing triangular cyclic turns

When the product of the two off-diagonal entries vanishes, both cyclic
orders have the same triangular orientation. Their shared diagonal is a
uniform turn block. The diagonal straight and reversal blocks are retained.
-/

namespace Turns.Cube

open Centralizer (Mat)
open Permutation (D opposite_entries)
open Walk (IsingIdentity rule cyclicTurns moment)

variable {A C M : Mat} {μ : ℂ}

/-- Removing the off-diagonal turn entries preserves every walk moment. -/
theorem triangular_moment (hA : A.IsDiag) (hC : C.IsDiag)
    (hz : M 0 1 * M 1 0 = 0) (n : ℕ) :
    moment (rule A C (cyclicTurns M (D * M * D))) n =
      moment (rule A C (fun _ _ => Matrix.diagonal M.diag)) n := by
  rw [opposite_entries]
  obtain ⟨i, j, hij, hM, hN⟩ : ∃ i j : Fin 2, i ≠ j ∧ M i j = 0 ∧
      (!![M 0 0, -M 0 1; -M 1 0, M 1 1] : Mat) i j = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨0, 1, by decide, h, by simp [h]⟩
    · exact ⟨1, 0, by decide, h, by simp [h]⟩
  apply CyclicWalk.moment_triangular hij
  · intro r s
    unfold rule cyclicTurns
    split_ifs <;> first | exact hA hij | exact hC hij | exact hM | exact hN
  · intro r s
    unfold rule
    split_ifs <;> first | exact hA hij | exact hC hij | exact Matrix.diagonal_apply_ne _ hij
  · intro r s l
    unfold rule cyclicTurns
    split_ifs <;> fin_cases l <;> simp

/-- The full identity is equivalent to one with a single diagonal turn block. -/
theorem triangular_ising_iff (hA : A.IsDiag) (hC : C.IsDiag)
    (hz : M 0 1 * M 1 0 = 0) :
    IsingIdentity μ (rule A C (cyclicTurns M (D * M * D))) ↔
      IsingIdentity μ (rule A C (fun _ _ => Matrix.diagonal M.diag)) := by
  simp only [Walk.identity_iff, Walk.Matches, triangular_moment hA hC hz]

theorem triangular_uniform (hA : A.IsDiag) (hC : C.IsDiag)
    (hz : M 0 1 * M 1 0 = 0)
    (h : IsingIdentity μ (rule A C (cyclicTurns M (D * M * D)))) :
    ∃ A' C' M', IsingIdentity μ (rule A' C' (fun _ _ => M')) :=
  ⟨A, C, _, (triangular_ising_iff hA hC hz).mp h⟩

/-- In the third alternative it suffices to consider a nonzero product
of off-diagonal entries. -/
theorem classify_ising_nontriangular (μ : ℂ) :
    (∃ T, CommonAction T ∧ IsingIdentity μ T) ↔
    (∃ a c b x y w : ℂ, IsingIdentity μ
      (rule (a • (1 : Mat)) (c • (1 : Mat)) (Spin.turn b x y w))) ∨
    (∃ A C M, IsingIdentity μ (rule A C (fun _ _ => M))) ∨
    (∃ A C M : Mat, A.IsDiag ∧ C.IsDiag ∧ M 0 1 * M 1 0 ≠ 0 ∧
      IsingIdentity μ (rule A C (cyclicTurns M (D * M * D)))) := by
  rw [classify_ising]
  constructor
  · rintro (hs | hu | ⟨A, C, M, hA, hC, hm⟩)
    · exact .inl hs
    · exact .inr (.inl hu)
    · by_cases hz : M 0 1 * M 1 0 = 0
      · exact .inr (.inl (triangular_uniform hA hC hz hm))
      · exact .inr (.inr ⟨A, C, M, hA, hC, hz, hm⟩)
  · rintro (hs | hu | ⟨A, C, M, hA, hC, _, hm⟩)
    · exact .inl hs
    · exact .inr (.inl hu)
    · exact .inr (.inr ⟨A, C, M, hA, hC, hm⟩)

end Turns.Cube
