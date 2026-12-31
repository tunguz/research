import Turns.GaugePermutation
import Turns.WalkSpinRoot

/-!
# Common rotation actions for each of the three families

In the cyclic case an axis permutation either preserves or reverses the
cyclic order. In the latter case a single diagonal involution exchanges the
two turn matrices.
-/

namespace Turns.Cube

open Centralizer (Mat GL₂ ActsOn)
open Permutation (D)
open Walk (rule cyclicTurns)

private theorem commute_D {X : Mat} (h : X.IsDiag) : Commute D X := by
  have hD : D.IsDiag := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hij rfl).elim
  change D * X = X * D
  rw [← h.diagonal_diag, ← hD.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

private theorem D_sq : D * D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]

private theorem order_of_axes : ∀ p : Equiv.Perm (Fin 3),
    (∀ i j, i ≠ j → (p j = p i + 1 ↔ j = i + 1)) ∨
    (∀ i j, i ≠ j → (p j = p i + 1 ↔ j ≠ i + 1)) := by
  decide +kernel

theorem cyclic_action {A C : Mat} (hA : A.IsDiag) (hC : C.IsDiag) (M : Mat) (g : G) :
    ∃ R : GL₂, ActsOn A C (cyclicTurns M (D * M * D)) g R := by
  rcases order_of_axes (axes g) with hp | hp
  · refine ⟨1, Commute.one_left A, Commute.one_left C, ?_⟩
    intro u v huv
    simp [cyclicTurns, hp _ _ huv]
  · refine ⟨⟨D, D, D_sq, D_sq⟩, commute_D hA, commute_D hC, ?_⟩
    intro u v huv
    change D * _ = _ * D
    simp only [cyclicTurns, rotate_fst, hp _ _ huv]
    by_cases h : v.1 = u.1 + 1
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), mul_assoc (D * M), D_sq, mul_one]
    · rw [ite_eq_right h, ite_eq_left h, ← mul_assoc, ← mul_assoc, D_sq, one_mul]

/-- The common implementing matrix may depend on the rotation. -/
def CommonAction (T : Walk.Blocks ℂ) : Prop :=
  ∃ (A C : Mat) (B : Walk.Blocks ℂ), T = rule A C B ∧
    ∀ g : G, ∃ R : GL₂, ActsOn A C B g R

/-- Each family specifies the whole rule, including both kinds of collinear move. -/
def NormalRule (T : Walk.Blocks ℂ) : Prop :=
  (∃ a c b x y w : ℂ, T = rule (a • (1 : Mat)) (c • (1 : Mat)) (Spin.turn b x y w)) ∨
  (∃ A C M, T = rule A C (fun _ _ => M)) ∨
  (∃ A C M : Mat, A.IsDiag ∧ C.IsDiag ∧ T = rule A C (cyclicTurns M (D * M * D)))

theorem NormalRule.common {T : Walk.Blocks ℂ} (h : NormalRule T) : CommonAction T := by
  rcases h with ⟨a,c,b,x,y,w,rfl⟩ | ⟨A,C,M,rfl⟩ | ⟨A,C,M,hA,hC,rfl⟩
  · exact ⟨_, _, _, rfl, Spin.actsOn_rule a c b x y w⟩
  · refine ⟨_, _, _, rfl, fun g => ⟨1, Commute.one_left _, Commute.one_left _, ?_⟩⟩
    intro u v _
    simp
  · exact ⟨_, _, _, rfl, cyclic_action hA hC M⟩

end Turns.Cube
