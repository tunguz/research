import Turns.ReversalWalkDiffThree
import Turns.ReversalWalkJacCube
import Turns.ReversalWalkSmall
import Turns.ReversalPolesInputs
import Turns.ReversalWalkSix

/-! # Ternary roots of all ordinary rows and of the divided row -/
noncomputable section
namespace Turns.Reversal
open MvPolynomial

theorem T_cube (n : ℕ) : ∃ g : MvPolynomial (Fin 9) (ZMod 3),
    map (Int.castRingHom (ZMod 3)) (T (3*n)) = g ^ 3 :=
  exists_cube _ (dvd_pderiv_coords _ (fun i => T_entry_dvd_three i n))

theorem U_cube : ∃ g : MvPolynomial (Fin 9) (ZMod 3),
    map (Int.castRingHom (ZMod 3)) U = g ^ 3 :=
  exists_cube _ (dvd_pderiv_coords _ U_entry_dvd_three)

namespace Poles

def dividedRow : ZPoly := eval₂Hom C insert U

theorem dividedRow_eq : 3 * dividedRow = reduced 18 - reduced 6 ^ 3 := by
  simpa only [map_sub, map_mul, map_pow, map_ofNat, dividedRow, reduced] using
    congrArg (eval₂Hom C insert) U_eq.symm

def reducedMod : Reversal.Poly →+* Poly :=
  (map (Int.castRingHom (ZMod 3))).comp (eval₂Hom C insert)

theorem reducedMod_apply (f : Reversal.Poly) :
    reducedMod f = eval₂ (Int.castRingHom Poly)
      (fun i => map (Int.castRingHom (ZMod 3)) (insert i)) f := by
  rw [reducedMod, RingHom.comp_apply, map_eval₂Hom]
  rw [RingHom.ext_int ((map (Int.castRingHom (ZMod 3))).comp C) (Int.castRingHom Poly)]
  rfl

theorem reducedMod_cube {f : Reversal.Poly} (h : ∃ g : MvPolynomial (Fin 9) (ZMod 3),
    map (Int.castRingHom (ZMod 3)) f = g ^ 3) :
    ∃ g : Poly, reducedMod f = g ^ 3 := by
  obtain ⟨g,hg⟩ := h
  let y : Fin 9 → Poly := fun i => map (Int.castRingHom (ZMod 3)) (insert i)
  refine ⟨eval₂Hom C y g, ?_⟩
  rw [reducedMod_apply, ← map_pow, ← hg]
  change _ = eval₂ C y _
  rw [eval₂_map, RingHom.ext_int (C.comp (Int.castRingHom (ZMod 3))) (Int.castRingHom Poly)]

theorem reduced_root (n : ℕ) :
    ∃ g : Poly, g ^ Residue.rootExponent n =
      map (Int.castRingHom (ZMod 3)) (if n = 18 then dividedRow else reduced n) := by
  rw [Residue.rootExponent]
  split
  next hd =>
    split
    · obtain ⟨g,hg⟩ := reducedMod_cube U_cube
      exact ⟨g,hg.symm⟩
    · obtain ⟨k,rfl⟩ := hd
      obtain ⟨g,hg⟩ := reducedMod_cube (T_cube k)
      exact ⟨g,hg.symm⟩
  · exact ⟨_, pow_one _⟩

def rootedRows (n : ℕ) : Poly := (reduced_root n).choose

theorem rootedRows_eq (n : ℕ) : rootedRows n ^ Residue.rootExponent n =
    map (Int.castRingHom (ZMod 3)) (if n = 18 then dividedRow else reduced n) :=
  (reduced_root n).choose_spec

theorem fourth_eq : fourth = reducedMod (T 4) := by
  rw [reducedMod_apply, eval_four]
  simp [insert, fourth, Reversal.fourth]
  have h : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  linear_combination (-(X 1)^4 + 5 * X 1 ^ 2 * X 4 - 3 * X 4 ^ 2 -
    X 6 ^ 2 + 3 * X 3 * X 2 ^ 2 - 3 * X 7 ^ 2 + 11 * X 4 * X 2 ^ 2 + 3 * X 2 ^ 4) * h

theorem sixth_eq : sixth ^ 3 = reducedMod (T 6) := by
  rw [reducedMod_apply, eval_six]
  simp [insert,sixth]
  ring

theorem decoded : Decoded dividedRow rootedRows := by
  refine ⟨dividedRow_eq, ?_⟩
  intro n _
  rw [row]
  split
  · subst n
    rw [ite_eq_right (by decide : 4 ≠ (18 : ℕ)), show Residue.rootExponent 4 = 1 by decide, pow_one]
    exact fourth_eq
  split
  · subst n
    rw [ite_eq_right (by decide : 6 ≠ (18 : ℕ)), show Residue.rootExponent 6 = 3 by decide]
    exact sixth_eq
  exact rootedRows_eq n

end Poles
end Turns.Reversal
