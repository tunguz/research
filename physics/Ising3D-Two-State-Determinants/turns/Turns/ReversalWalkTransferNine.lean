import Turns.ReversalWalkTransferProof
import Turns.ReversalWalkProject
import Turns.ReversalWalkCube
import Turns.ReversalWalkBitsNine

/-!
# A mod-nine projection for the divided eighteenth row

Only the order-eighteen transfer needs to be computed modulo nine.
The sixth row can be replaced by any lift of its reduction modulo three
before cubing. Three monomials suffice, even for projections in which
their exponents collide.
-/

noncomputable section
namespace Turns.Reversal.Packed.Nine
open MvPolynomial ReversalMixed.Walks Poles

def variableAt (m : ℕ) (w : Weights) (j : Fin 8) : Ring m :=
  AddMonoidAlgebra.single (w j : ZMod m) 1

def project (m : ℕ) (w : Weights) : ZPoly →+* Ring m :=
  eval₂Hom (Int.castRingHom (Ring m)) (variableAt m w)

theorem project_reduced (m : ℕ) (w : Weights) {n : ℕ} (hn : 0 < n) (hb : 2*n ≤ 30) :
    project m w (reduced (2*n)) =
      close (inputsX (variableAt m w)) (newRoot (inputsX (variableAt m w)) n) :=
  (transferred (variableAt m w) hn hb).symm

def down : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) _

theorem down_project (m : ℕ) (w : Weights) (p : ZPoly) :
    AddMonoidAlgebra.mapRingHom (ZMod m) down (project m w p) =
      Packed.project m w (map (Int.castRingHom (ZMod 3)) p) := by
  rw [project, Packed.project, map_eval₂Hom]
  change _ = eval₂ _ _ (map _ p)
  rw [eval₂_map]
  exact eval₂Hom_congr (RingHom.ext_int _ _)
    (funext fun i => by simp [variableAt,Packed.variableAt]) rfl

def liftSix : ZPoly := X 7 ^ 3 - X 1 ^ 6 - X 4 ^ 3

theorem liftSix_mod : (3 : ZPoly) ∣ reduced 6 - liftSix := by
  rw [dvd_iff_map (ZMod 3), map_sub, sub_eq_zero]
  change reducedMod (T 6) = _
  rw [← sixth_eq, sixth, liftSix, map_sub, map_sub, map_pow, map_pow, map_pow,
    map_X, map_X, map_X, sub_pow_char, sub_pow_char, ← pow_mul]

theorem liftSix_cube (m : ℕ) (w : Weights) :
    project m w (reduced 6) ^ 3 = project m w liftSix ^ 3 := by
  obtain ⟨b,hb⟩ := map_dvd (project m w) liftSix_mod
  rw [map_sub, map_ofNat, sub_eq_iff_eq_add] at hb
  rw [hb]
  have h9 : (9 : Ring m) = 0 := by
    have he := congrArg (AddMonoidAlgebra.singleZeroRingHom : ZMod 9 →+* Ring m)
      (by decide : (9 : ZMod 9) = 0)
    rwa [map_ofNat, map_zero] at he
  linear_combination (3*b^3+3*b^2*project m w liftSix+b*(project m w liftSix)^2)*h9

theorem divided_eq (m : ℕ) (w : Weights) :
    3 * project m w dividedRow =
      project m w (reduced 18) - project m w liftSix ^ 3 := by
  rw [← liftSix_cube, ← map_pow, ← map_sub, ← dividedRow_eq, map_mul, map_ofNat]

end Turns.Reversal.Packed.Nine

