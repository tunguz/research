import Turns.CycleRowOrbitWord
import Turns.CycleRowDivNine
import Turns.CycleRowOrbitCube
import Mathlib.Tactic.LinearCombination

/-! # Descent of the nine-term orbit congruence through the quadratic algebra

The chosen lift of Frobenius acts by conjugation on the auxiliary
square root of minus one. Projection onto the first coordinate reflects
divisibility by nine. No assumption on the characteristic is needed.
-/

noncomputable section
namespace Turns.CycleRow.Nine
open Walk
open Residue (Var)
variable {R : Type*} [CommRing R]

private def lift (φ : R →+* R) : QuadraticAlgebra R (-1) 0 →+* QuadraticAlgebra R (-1) 0 where
  toFun x := ⟨φ x.re, -φ x.im⟩
  map_one' := by
    ext
    · exact map_one φ
    · change -φ 0 = 0
      simp
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp; ring
  map_mul' := by intros; ext <;> simp; ring

private theorem lift_dvd (φ : R →+* R) (hφ : ∀ x, 3 ∣ x^3 - φ x)
    (x : QuadraticAlgebra R (-1) 0) : 3 ∣ x^3 - lift φ x := by
  obtain ⟨a,ha⟩ := hφ x.re
  obtain ⟨b,hb⟩ := hφ x.im
  refine ⟨⟨a - x.re * x.im^2, -b + x.re^2 * x.im⟩, ?_⟩
  have hr : (3 : QuadraticAlgebra R (-1) 0).re = 3 := rfl
  have hi : (3 : QuadraticAlgebra R (-1) 0).im = 0 := rfl
  ext <;> simp [lift, pow_succ, hr, hi]
  · linear_combination ha
  · linear_combination -hb

private theorem lift_apply (φ : R →+* R) (x : R) :
    lift φ (algebraMap R (QuadraticAlgebra R (-1) 0) x) = algebraMap R (QuadraticAlgebra R (-1) 0) (φ x) := by
  ext <;> simp [lift]

private theorem trace_dvd (φ : R →+* R)
    (H : ∀ A C M N : Mat R, let T := rule A C (cyclicTurns M N)
      9 ∣ (∑ w : Word 18 with rootedWord w, wtCT T 0 w) -
        φ (∑ a : Fin 3, ∑ w : Word 6 with rootedWord w, wtCT T a w))
    (z : Var → R) (i : R) (hi : i^2 = -1) :
    9 ∣ rooted z 18 - φ (rooted z 6 + lineRooted z 6 1 + lineRooted z 6 2) := by
  have hd : 1 * z .d = z .d := one_mul _
  have h : let T := blocks z i 1 (z .d)
      9 ∣ (∑ w : Word 18 with rootedWord w, wtCT T 0 w) -
        φ (∑ a : Fin 3, ∑ w : Word 6 with rootedWord w, wtCT T a w) := H _ _ _ _
  dsimp only at h
  rw [Fin.sum_univ_three, zero_sum, zero_sum, line_sum _ _ 1 (by decide),
    line_sum _ _ 2 (by decide)] at h
  rw [lineRooted_eq hi hd, lineRooted_eq hi hd, rooted, rooted, ← trace_mat i 1 (z .d),
    ← trace_mat i 1 (z .d), mat_suffix hi hd, mat_suffix hi hd]
  exact h

theorem _root_.Turns.CycleRow.rooted_nine
    (φ : R →+* R) (hφ : ∀ x, 3 ∣ x^3 - φ x) (z : Var → R) :
    9 ∣ rooted z 18 - φ (rooted z 6 + lineRooted z 6 1 + lineRooted z 6 2) := by
  apply (QuadraticAlgebra.algebraMap_dvd_iff_dvd (a := (-1 : R)) (b := 0)).mp
  rw [map_ofNat, map_sub, ← lift_apply, map_add (algebraMap R _),
    map_add (algebraMap R _), map_rooted, map_rooted,
    map_lineRooted, map_lineRooted]
  apply trace_dvd _ (orbit_nine _ (lift_dvd φ hφ)) _ QuadraticAlgebra.omega
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  simp

end Turns.CycleRow.Nine
