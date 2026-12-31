import Turns.Centralizer
import Turns.Cube

/-! # Common internal actions on cubic turns

The straight and reversal indices are fixed by the rotation group.
The other indices are ordered pairs of perpendicular rays. This gives
exactly the simultaneous conjugations needed for the two-state model.
-/

namespace Turns.Centralizer

open Cube Matrix
open scoped MatrixGroups

/-- The intertwining equations for a single rotation. -/
structure ActsOn (A C : Mat) (B : Ray → Ray → Mat) (g : G) (R : GL₂) : Prop where
  straight : Commute (R : Mat) A
  reverse : Commute (R : Mat) C
  turn : ∀ u v : Ray, u.1 ≠ v.1 → (R : Mat) * B u v = B (rotate g u) (rotate g v) * (R : Mat)

private inductive Index
  | straight
  | reverse
  | turn (p : Turn)

private def moved (g : G) : Index → Index
  | .straight => .straight
  | .reverse => .reverse
  | .turn p => .turn (rotateTurn g p)

private instance : MulAction G Index where
  smul := moved
  one_smul i := by
    change moved 1 i = i
    cases i <;> simp [moved, rotateTurn]
  mul_smul g h i := by
    change moved (g * h) i = moved g (moved h i)
    cases i <;> simp [moved, rotateTurn, rotate_mul]

private def blocks (A C : Mat) (B : Ray → Ray → Mat) : Index → Mat
  | .straight => A
  | .reverse => C
  | .turn p => B p.val.1 p.val.2

variable {A C : Mat} {B : Ray → Ray → Mat}

/-- The intertwining formulation agrees with simultaneous conjugation.
Only the implementing matrix needs to be invertible. -/
theorem actsOn_iff_conj {g : G} {R : GL₂} :
    ActsOn A C B g R ↔
      (R : Mat) * A * ↑R⁻¹ = A ∧ (R : Mat) * C * ↑R⁻¹ = C ∧
      ∀ u v : Ray, u.1 ≠ v.1 → (R : Mat) * B u v * ↑R⁻¹ = B (rotate g u) (rotate g v) := by
  have eq (X Y : Mat) : (R : Mat) * X * ↑R⁻¹ = Y ↔ (R : Mat) * X = Y * (R : Mat) := by
    constructor
    · intro h
      rw [← h, Units.inv_mul_cancel_right]
    · intro h
      rw [h, Units.mul_inv_cancel_right]
  simp only [eq]
  exact ⟨fun h => ⟨h.straight.eq, h.reverse.eq, h.turn⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

private theorem implements_iff_actsOn {g : G} {R : GL₂} :
    Implements (blocks A C B) g R ↔ ActsOn A C B g R := by
  constructor
  · intro h
    exact ⟨h .straight, h .reverse, fun u v huv => h (.turn ⟨(u, v), huv⟩)⟩
  · intro h i
    cases i with
    | straight => exact h.straight.eq
    | reverse => exact h.reverse.eq
    | turn p => exact h.turn _ _ p.property

/-- The local changes of basis for the cubic model can be replaced by
lifts of a projective representation, with all original blocks unchanged. -/
theorem projective_turns (hlocal : ∀ g : G, ∃ R : GL₂, ActsOn A C B g R) :
    ∃ ρ : G →* PGL(2, ℂ), ∀ (g : G) (R : GL₂),
      ProjGenLinGroup.mk R = ρ g → ActsOn A C B g R := by
  simp only [← implements_iff_actsOn] at hlocal ⊢
  exact projective_action hlocal

end Turns.Centralizer
