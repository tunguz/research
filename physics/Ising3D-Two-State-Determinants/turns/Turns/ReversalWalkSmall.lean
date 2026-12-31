import Turns.ReversalWalkFourth
import Turns.ReversalWalkDiv

/-!
# The first invariant rows before the reversal relation

Specializing identities from all triples over the algebraic closure of
the rationals gives polynomial identities over the integers, including
the vanishing of every odd row.
-/
noncomputable section
namespace Turns.Reversal
open Walk MvPolynomial

theorem T_odd (n : ℕ) (hn : n % 2 = 1) : T n = 0 := by
  apply int_ext_of_coords
  intro A B C
  rw [eval₂_zero]
  have h := Unit.moment_odd (rule A C (fun _ _ => B)) n hn
  rw [moment_eq] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem T_zero : T 0 = 2 := by
  apply int_ext_of_coords
  intro A B C
  rw [← rooted_eq, walkBlock_zero]
  simp

theorem T_two : T 2 = X 2 ^ 2 - 2 * X 5 := by
  apply int_ext_of_coords
  intro A B C
  have hv : visits 2 start start 0 = [[2,2]] := by decide +kernel
  rw [← rooted_eq, block_visits, hv]
  have h₂ : letter A B C 2 = C := rfl
  simp [h₂, trace_square, coords]

theorem T_four : T 4 = fourth X + (X 2 ^ 2 - 2 * X 5)^2 := by
  apply int_ext_of_coords
  intro A B C
  rw [← rooted_eq, block_four, trace_square]
  simp [fourth,coords]
  ring

variable {R : Type*} [CommRing R]

theorem eval_two (x : Fin 9 → R) :
    eval₂ (Int.castRingHom R) x (T 2) = x 2 ^ 2 - 2 * x 5 := by
  simp [T_two]

theorem eval_four (x : Fin 9 → R) :
    eval₂ (Int.castRingHom R) x (T 4) = fourth x + (x 2 ^ 2 - 2 * x 5)^2 := by
  simp [T_four,fourth]

theorem U_homogeneous : IsWeightedHomogeneous wt U 18 := by
  have h : IsWeightedHomogeneous wt (T 18 - T 6 ^ 3) 18 :=
    (T_homogeneous 18).sub ((T_homogeneous 6).pow 3)
  rw [U_eq, show (3 : Poly) = C (3 : ℤ) by simp] at h
  intro d hd
  apply h
  rw [coeff_C_mul]
  exact mul_ne_zero (by decide) hd

end Turns.Reversal
