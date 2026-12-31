import Turns.Axis
import Turns.Walk

/-! # State ordering in the signed axis matrix

The Fourier matrix groups the three positive rays first and then the three
negative rays. Within each ray it keeps the two internal states together.
-/

namespace Turns.Axis

open Matrix

abbrev Triple := Fin 2 ⊕ Fin 2 ⊕ Fin 2

private def place (i : Fin 3) (k : Fin 2) : Triple :=
  ![.inl k, .inr (.inl k), .inr (.inr k)] i

private def unpack (b : Bool) : Triple → Walk.State :=
  Sum.elim (fun k => ((0,b), k)) (Sum.elim (fun k => ((1,b), k)) (fun k => ((2,b), k)))

/-- Reorder walk states by orientation, axis and internal state. -/
def stateEquiv : Walk.State ≃ Triple ⊕ Triple where
  toFun i := if i.1.2 then .inl (place i.1.1 i.2) else .inr (place i.1.1 i.2)
  invFun := Sum.elim (unpack true) (unpack false)
  left_inv := by
    rintro ⟨⟨i,b⟩,k⟩
    cases b <;> fin_cases i <;> rfl
  right_inv := by
    rintro ((k|k|k)|(k|k|k)) <;> rfl

variable {R : Type*} [CommRing R]

/-- The positive-ray turns in order 12, 23, 31, 21, 32, 13. -/
def axes (A B C D E F : Pair R) : Fin 3 → Fin 3 → Pair R :=
  ![![0,A,F], ![D,0,B], ![C,E,0]]

@[simp] theorem axes_diag (A B C D E F : Pair R) (i : Fin 3) :
    axes A B C D E F i i = 0 := by
  fin_cases i <;> rfl

private theorem weights_at (x : Fin 3 → R) (i j : Fin 3) (k l : Fin 2) :
    weights x (place i k) (place j l) = if i = j ∧ k = l then x i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [weights, place, Matrix.one_apply]

private theorem weighted_turns_at (x : Fin 3 → R) (A B C D E F : Pair R)
    (i j : Fin 3) (k l : Fin 2) :
    (weights x * turns A B C D E F) (place i k) (place j l) =
      x i * axes A B C D E F i j k l := by
  simp only [weights, turns, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, fromBlocks_mul_fromRows, Matrix.smul_mul, Matrix.one_mul]
  fin_cases i <;> fin_cases j <;> simp [place, axes]

/-- An entry of the signed matrix in walk coordinates. Only perpendicular
turns out of a negative ray receive the extra sign. -/
theorem signedRays_entry (a : R) (p q η : Fin 3 → R) (A B C D E F : Pair R)
    (i j : Walk.State) :
    signedRays a p q η A B C D E F (stateEquiv i) (stateEquiv j) =
      (if i = j then 1 else 0) - (if i.1.2 then p i.1.1 else q i.1.1) *
        ((if i.1 = j.1 then a • (1 : Pair R)
          else (if i.1.2 then (1 : R) else η i.1.1) • axes A B C D E F i.1.1 j.1.1) i.2 j.2) := by
  rcases i with ⟨⟨i,b⟩,k⟩
  rcases j with ⟨⟨j,c⟩,l⟩
  cases b <;> cases c <;> by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [stateEquiv, signedRays, rays, weights_at, weighted_turns_at, hij, hkl] <;>
    ring

end Turns.Axis
