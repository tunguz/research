import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite

/-!
# The action on the three coordinate axes

Label the four body diagonals by 0, 1, 2, 3.  Axis i corresponds to the partition
of the diagonals into the pair containing 0 and i+1, and its complement.
The coordinate half-turns swap both pairs.  Conjugation on those three
elements gives the action on the axes.
-/

namespace Turns.Cube

open Equiv

/-- Permutations of the four body diagonals. -/
abbrev G := Perm (Fin 4)

theorem card_group : Fintype.card G = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Half-turn around a coordinate axis. -/
def flip (i : Fin 3) : G :=
  swap 0 i.succ * swap (i + 1).succ (i + 2).succ

theorem flip_zero : ∀ i : Fin 3, flip i 0 = i.succ := by decide +kernel

theorem flip_inj : Function.Injective flip := by
  intro i j h
  apply Fin.succ_injective
  rw [← flip_zero, ← flip_zero, h]

theorem flip_ne_one : ∀ i : Fin 3, flip i ≠ 1 := by decide +kernel

theorem flip_sq : ∀ i : Fin 3, flip i * flip i = 1 := by decide +kernel

theorem flip_mul_next : ∀ i : Fin 3, flip i * flip (i + 1) = flip (i + 2) := by
  decide +kernel

/-- The unique sign change sending diagonal 0 to d. -/
def translate (d : Fin 4) : G := Fin.cases (motive := fun _ => G) 1 flip d

theorem translate_zero : ∀ d : Fin 4, translate d 0 = d := by decide +kernel

/-- Cancel the sign change, then take the permutation of the three nonzero labels. -/
def axisPerm (g : G) : Perm (Fin 3) :=
  (Perm.decomposeFin (translate (g 0) * g)).2

private theorem conj_flip_aux :
    ∀ (g : G) (i : Fin 3), g * flip i * g⁻¹ = flip (axisPerm g i) := by
  decide +kernel

/-- The induced permutation of the three coordinate axes. -/
def axes : G →* Perm (Fin 3) where
  toFun := axisPerm
  map_one' := by decide +kernel
  map_mul' g h := by
    apply Perm.ext
    intro i
    apply flip_inj
    rw [Perm.mul_apply, ← conj_flip_aux, ← conj_flip_aux, ← conj_flip_aux, mul_inv_rev]
    simp only [mul_assoc]

theorem conj_flip (g : G) (i : Fin 3) : g * flip i * g⁻¹ = flip (axes g i) :=
  conj_flip_aux g i

theorem axes_ker : ∀ g : G, axes g = 1 ↔ g = 1 ∨ ∃ i, g = flip i := by
  decide +kernel

theorem axes_flip (i : Fin 3) : axes (flip i) = 1 :=
  (axes_ker _).2 (.inr ⟨i, rfl⟩)

/-- Realize an axis permutation by the body-diagonal permutation fixing diagonal 0. -/
def liftAxes (a : Perm (Fin 3)) : G := Perm.decomposeFin.symm (0, a)

theorem axes_lift : ∀ a : Perm (Fin 3), axes (liftAxes a) = a := by decide +kernel

theorem axes_surjective : Function.Surjective axes := fun a => ⟨_, axes_lift a⟩

end Turns.Cube
