import Turns.GaugePermutation
import Turns.WalkSpin
import Turns.Identity

/-!
# Triangular endpoints preserve all walk moments

A common vanishing off-diagonal entry makes every word triangular in
the same orientation. Its trace depends only on the two diagonal entries
of each transition. We apply this directly to the cyclic signs.
-/

namespace Turns.CyclicWalk

open Spin (chain)

variable {R : Type*} [CommRing R]

private theorem chain_triangular {T : Walk.Blocks R} {i j : Fin 2}
    (hij : i ≠ j) (ht : ∀ r s, T r s i j = 0)
    (r s : Walk.Ray) (zs : List Walk.Ray) : chain T r s zs i j = 0 := by
  induction zs generalizing r with
  | nil => exact ht r s
  | cons z zs ih =>
    rw [chain, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have alt : ∀ i j k : Fin 2, i ≠ j → k = i ∨ k = j := by decide
    rcases alt i j k hij with rfl | rfl
    · rw [ih z, mul_zero]
    · rw [ht, zero_mul]

private theorem chain_diag {T W : Walk.Blocks R} {i j : Fin 2}
    (hij : i ≠ j) (ht : ∀ r s, T r s i j = 0) (hw : ∀ r s, W r s i j = 0)
    (hd : ∀ r s l, T r s l l = W r s l l)
    (r s : Walk.Ray) (zs : List Walk.Ray) (l : Fin 2) :
    chain T r s zs l l = chain W r s zs l l := by
  induction zs generalizing r with
  | nil => exact hd r s l
  | cons z zs ih =>
    rw [chain, chain, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : k = l
    · rw [e, hd, ih]
    have alt : ∀ i j k l : Fin 2, i ≠ j → k ≠ l →
        (l = i ∧ k = j) ∨ (k = i ∧ l = j) := by decide
    rcases alt i j k l hij e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ht, hw, zero_mul]
    · simp only [chain_triangular hij ht, chain_triangular hij hw, mul_zero]

/-- The trace identity holds at each length over any commutative ring. -/
theorem moment_triangular {T W : Walk.Blocks R} {i j : Fin 2}
    (hij : i ≠ j) (ht : ∀ r s, T r s i j = 0) (hw : ∀ r s, W r s i j = 0)
    (hd : ∀ r s l, T r s l l = W r s l l) (k : ℕ) :
    Walk.moment T k = Walk.moment W k := by
  apply Walk.moment_eq_of_trace_eq
  intro r zs
  simp only [Matrix.trace, Matrix.diag_apply, chain_diag hij ht hw hd]

theorem moment_cyclic [NoZeroDivisors R] (a b x u v y : R) (huv : u * v = 0) (k : ℕ) :
    Walk.moment (Walk.rule !![a,0;0,b] 0 (Walk.cyclicTurns !![x,u;v,y] !![x,-u;-v,y])) k =
    Walk.moment (Walk.rule !![a,0;0,b] 0 (fun _ _ => !![x,0;0,y])) k := by
  rcases mul_eq_zero.mp huv with rfl | rfl
  · apply moment_triangular (i := 0) (j := 1) (by decide)
    · intro r s; unfold Walk.rule Walk.cyclicTurns; split_ifs <;> simp
    · intro r s; unfold Walk.rule; split_ifs <;> simp
    · intro r s l; unfold Walk.rule Walk.cyclicTurns; split_ifs <;> fin_cases l <;> rfl
  · apply moment_triangular (i := 1) (j := 0) (by decide)
    · intro r s; unfold Walk.rule Walk.cyclicTurns; split_ifs <;> simp
    · intro r s; unfold Walk.rule; split_ifs <;> simp
    · intro r s l; unfold Walk.rule Walk.cyclicTurns; split_ifs <;> fin_cases l <;> rfl

/-- Transfer the full formal power series identity to the diagonal model. -/
theorem identity_iff (μ a b x u v y : ℂ) (huv : u * v = 0) :
    Walk.IsingIdentity μ (Walk.rule !![a,0;0,b] 0 (Walk.cyclicTurns !![x,u;v,y] !![x,-u;-v,y])) ↔
    Walk.IsingIdentity μ (Walk.rule !![a,0;0,b] 0 (fun _ _ => !![x,0;0,y])) := by
  simp only [Walk.identity_iff, Walk.Matches, moment_cyclic a b x u v y huv]

end Turns.CyclicWalk
