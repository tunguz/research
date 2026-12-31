import Turns.CycleRowOrbitCube
import Turns.CycleRowBridge
import Mathlib.Tactic.LinearCombination

/-! # The degree-six row from a two-step walk

The two nontrivial cubic twists contribute equal terms, and the
untwisted trace vanishes by the reversal relation.
-/

noncomputable section
namespace Turns.CycleRow
open Walk
open Residue (Var)

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 3000000 in
private theorem line_two (z : Var → R) (j : Fin 3) (hj : j ≠ 0) :
    lineRooted z 2 j =
      2 * (2 * z .c * (z .x + z .y) + (z .x)^2 - (z .y)^2 + z .d) := by
  fin_cases j
  · contradiction
  all_goals
    simp [lineRooted, lineSuffix, Fintype.sum_prod_type,
      Fin.sum_univ_three, root, prepend, rev, start, advance]
    ring

private theorem two_zero (z : Var → R) : rooted z 2 = 0 := by
  have back : ∀ r : Ray, -step r + (-step root + 0) = 0 ↔ r = (0,false) := by
    intro r
    rw [neg_add_eq_zero]
    simp only [add_zero]
    constructor
    · intro h
      have f := congrFun h 0
      rcases r with ⟨r,b⟩; fin_cases r <;> cases b <;> norm_num [step,root] at f
      rfl
    · intro h
      rw [h]; funext k; fin_cases k <;> norm_num [step,root]
  simp only [rooted, suffix, back]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, root, prepend, rev,
    start, advance]

theorem rooted_six [CharP R 3] (z : Var → R) :
    rooted z 6 = (z .d + (z .x^2 - z .y^2 - z .c * (z .x + z .y)))^3 := by
  rw [show 6 = 2*3 from rfl, rooted_cube, two_zero, line_two z 1 (by decide),
      line_two z 2 (by decide)]
  have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  congr 1
  linear_combination (z .x^2 - z .y^2 + z .d + 3*z .c*(z .x + z .y)) * h3

theorem row_six (rows : ℕ → Residue.Poly) :
    Residue.row rows 6 ^ Residue.rootExponent 6 = reduce (T 6) := by
  rw [reduce_T, rooted_six, Residue.row, ite_eq_left rfl]
  rfl

end Turns.CycleRow
