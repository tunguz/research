import Turns.CubeIsing
import Turns.RationalComplex
import Turns.Orders

/-!
# The nontriangular cyclic branch over a number field

Both off-diagonal entries may be chosen equal to the same nonzero square
root. The polynomial specialization preserves this condition and the
original multiplier at every order. The zero-product case is handled in
`CubeTriangular`.
-/
noncomputable section

namespace Turns.CyclicDescent

open Walk
open MvPolynomial
open Permutation (D)

variable {R : Type*} [CommRing R]

def model (p : Fin 7 → R) : Blocks R :=
  rule !![p 0, 0; 0, p 1] !![p 2, 0; 0, p 3]
    (cyclicTurns !![p 4, p 6; p 6, p 5] !![p 4, -p 6; -p 6, p 5])

theorem eval_model [Algebra ℚ R] (p : Fin 7 → R) :
    mapBlocks (aeval p) (model (X : Fin 7 → MvPolynomial (Fin 7) ℚ)) = model p := by
  funext u v
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [model, mapBlocks, rule, cyclicTurns, Matrix.map_apply] <;>
    split_ifs <;> simp

private def adjust (u w : ℂ) (hu : u ≠ 0) (hw : w ≠ 0) : (Mat ℂ)ˣ :=
  ⟨!![u,0;0,w], !![u⁻¹,0;0,w⁻¹],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu, hw],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu, hw]⟩

set_option maxHeartbeats 2000000 in
theorem symmetric (A C M : Mat ℂ) (hA : A.IsDiag) (hC : C.IsDiag)
    (hn : M 0 1 * M 1 0 ≠ 0) {μ : ℂ}
    (hm : IsingIdentity μ (rule A C (cyclicTurns M (D * M * D)))) :
    ∃ p : Fin 7 → ℂ, p 6 ≠ 0 ∧ IsingIdentity μ (model p) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (M 0 1 * M 1 0) zero_lt_two
  have hw' : w ≠ 0 := fun e => hn (by rw [← hw, e]; norm_num)
  have hu := left_ne_zero_of_mul hn
  let P := adjust (M 0 1) w hu hw'
  let p := ![A 0 0, A 1 1, C 0 0, C 1 1, M 0 0, M 1 1, w]
  refine ⟨p,hw',?_⟩
  have e : Walk.gauge (fun _ => P) (rule A C (cyclicTurns M (D * M * D))) = model p := by
    funext u v
    have ha₁ := hA (show (0 : Fin 2) ≠ 1 by decide)
    have ha₂ := hA (show (1 : Fin 2) ≠ 0 by decide)
    have hc₁ := hC (show (0 : Fin 2) ≠ 1 by decide)
    have hc₂ := hC (show (1 : Fin 2) ≠ 0 by decide)
    simp only [Permutation.opposite_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [model, Walk.gauge, rule, cyclicTurns] <;> split_ifs <;>
      simp [P, p, adjust, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha₁, ha₂, hc₁, hc₂, hu] <;>
      field_simp <;> linear_combination -hw
  rw [← e]
  exact (Cube.gauge_identity_iff _ _ _).mpr hm

theorem descent {μ : ℂ} {p : Fin 7 → ℂ} (hp : p 6 ≠ 0)
    (hm : IsingIdentity μ (model p)) :
    ∃ (q : ℚ), q ≠ 0 ∧ algebraMap ℚ ℂ q = μ ∧
      ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
        ∃ y : Fin 7 → K, y 6 ≠ 0 ∧ Matches Pressure.coeff (algebraMap ℚ K q) (model y) := by
  obtain ⟨q, hq⟩ := Rational.identity_multiplier hm
  refine ⟨q, fun e => hm.nonzero (by rw [← hq, e, map_zero]), hq, ?_⟩
  let T := model (X : Fin 7 → MvPolynomial (Fin 7) ℚ)
  have h : Matches Pressure.coeff (aeval p (C q)) (mapBlocks (aeval p) T) := by
    rw [aeval_C, hq, show mapBlocks (aeval p) T = model p from eval_model p]
    exact (identity_iff _ _).mp hm
  obtain ⟨K,hK,y,hy,hne⟩ := Specialization.exists_numberField_of_rat_avoiding
    (matchEquation Pressure.coeff (C q) T) (fun _ : Unit => X 6) p
    ((matches_iff_aeval _ _ _ p).mp h) (fun _ => by simpa using hp)
  have he := (matches_iff_aeval _ _ _ y).mpr hy
  rw [aeval_C, show mapBlocks (aeval y) T = model y from eval_model y] at he
  exact ⟨K,hK,y,by simpa using hne (),he⟩

end Turns.CyclicDescent
