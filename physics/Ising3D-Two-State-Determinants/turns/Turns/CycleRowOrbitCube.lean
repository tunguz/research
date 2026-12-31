import Turns.CycleRowOrbit
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! # Reduction of the short cubic orbit identity to six coordinates

An auxiliary quadratic algebra supplies a square root of minus one even
when the coefficient ring itself has none. The embedding is injective,
so the resulting identity descends to the original ring.
-/

noncomputable section
namespace Turns.CycleRow
open Walk
open Residue (Var)

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_lineSuffix (φ : R →+* S) (z : Var → R) (t : Ray) (n : ℕ) (r : Ray) (p : ℤ) :
    φ ∘ lineSuffix z t n r p = lineSuffix (φ ∘ z) t n r p := by
  induction n generalizing r p with
  | zero =>
    rw [lineSuffix, lineSuffix]
    split
    · funext j; fin_cases j <;> simp [start]
    · funext j; simp
  | succ n ih =>
    rw [lineSuffix, lineSuffix]
    funext j
    simp only [Function.comp_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrFun ((map_prepend φ z r s _).trans
      (congrArg (prepend (φ ∘ z) r s) (ih s _))) j

theorem map_lineRooted (φ : R →+* S) (z : Var → R) (n : ℕ) (j : Fin 3) :
    φ (lineRooted z n j) = lineRooted (φ ∘ z) n j := by
  rw [lineRooted, lineRooted, map_mul, map_ofNat, ← map_lineSuffix]
  rfl

private theorem cube_aux [CharP R 3] (z : Var → R) (n : ℕ) (i : R) (hi : i^2 = -1) :
    rooted z (n * 3) = (rooted z n + lineRooted z n 1 + lineRooted z n 2)^3 := by
  have hd : 1 * z .d = z .d := one_mul _
  rw [lineRooted_eq hi hd, lineRooted_eq hi hd, rooted, rooted,
    ← trace_mat i 1 (z .d), ← trace_mat i 1 (z .d), mat_suffix hi hd, mat_suffix hi hd]
  exact trace_cube _ _ _ _ _

theorem rooted_cube [CharP R 3] (z : Var → R) (n : ℕ) :
    rooted z (n * 3) = (rooted z n + lineRooted z n 1 + lineRooted z n 2)^3 := by
  let F := QuadraticAlgebra R (-1) 0
  let φ := algebraMap R F
  have hf : Function.Injective φ := QuadraticAlgebra.algebraMap_injective
  let : CharP F 3 := ⟨fun n => by
    rw [← map_natCast φ, ← map_zero φ, hf.eq_iff, CharP.cast_eq_zero_iff R 3]⟩
  apply hf
  rw [map_rooted, map_pow, map_add, map_add, map_rooted, map_lineRooted, map_lineRooted]
  exact cube_aux _ _ QuadraticAlgebra.omega (by
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    simp)

end Turns.CycleRow
