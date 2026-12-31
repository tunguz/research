import Turns.ReversalWalkDiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# A differential test for the nine coordinates in characteristic three

Use the twelve generic matrix entries. The two off-diagonal derivatives
and the difference of the diagonal derivatives in each matrix give three
copies of the same three-by-three linear system. Its determinant becomes
one on the triple of matrix units E₁₁, E₁₂, E₂₁. Hence the coefficient of
every derivative with respect to an invariant is divisible by three if
all twelve entry derivatives are divisible by three.
-/
noncomputable section
namespace Turns.Reversal.Jacobian
open MvPolynomial Matrix

def point : Fin 9 → Generic := coords (gen 0) (gen 1) (gen 2)

def pullback : Poly →+* Generic := eval₂Hom (Int.castRingHom Generic) point

/-- Chain rule with the generic entries as underlying variables. -/
theorem chain (f : Poly) (i : Entry) :
    pderiv i (pullback f) =
      ∑ j : Fin 9, pullback (pderiv j f) * pderiv i (point j) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pullback]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hx : pullback (X j) = point j := eval₂Hom_X' _ _ _
    rw [map_mul, pderiv_mul, hp, hx]
    simp only [pderiv_mul, map_add, map_mul, hx, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp [pderiv_X, Pi.single_apply]

def M : Matrix (Fin 3) (Fin 3) Generic :=
  Matrix.of fun r k =>
    ![gen k 0 0 - gen k 1 1, gen k 0 1, gen k 1 0] r

theorem det_unit_test : ¬ (3 : Generic) ∣ M.det := by
  let e := subst (R := ℤ) !![1,0;0,0] !![0,1;0,0] !![0,0;1,0]
  have hv : e M.det = 1 := by
    simp [e, Matrix.det_fin_three, M, gen, subst, letter]
  intro h
  have hp := map_dvd e h
  rw [hv, map_ofNat] at hp
  norm_num at hp

theorem solve (v : Fin 3 → Generic) (h : ∀ r, (3 : Generic) ∣ (M *ᵥ v) r)
    (k : Fin 3) : (3 : Generic) ∣ v k := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : (3 : Generic) ∣ (M.adjugate *ᵥ (M *ᵥ v)) k := by
    rw [Matrix.mulVec, dotProduct]
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (h i) _
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    dvd_iff_map (ZMod 3), map_mul, mul_eq_zero] at hd
  exact (dvd_iff_map (ZMod 3) _).mpr (hd.resolve_left (mt (dvd_iff_map (ZMod 3) _).mpr det_unit_test))


/-- The three unknowns for each pair of off-diagonal derivatives and
the difference of diagonal derivatives. -/
def vars (u : Fin 9 → Generic) (k : Fin 3) : Fin 3 → Generic :=
  ![![-u 3, u 6, u 7], ![u 6, -u 4, u 8], ![u 7, u 8, -u 5]] k

def grad (u : Fin 9 → Generic) (i : Entry) : Generic :=
  ∑ j : Fin 9, u j * pderiv i (point j)

def L (k : Fin 3) (i j : Fin 2) (u : Fin 9 → Generic) : Generic :=
  (if i = j then u (k.castLE (by decide : 3 ≤ 9)) else 0) +
  ∑ l : Fin 3, (gen l j i - if l = k ∧ i = j then (gen l).trace else 0) * vars u k l

set_option maxHeartbeats 3000000 in
theorem grad_formula (u : Fin 9 → Generic) (k : Fin 3) (i j : Fin 2) :
    grad u (k,i,j) = L k i j u := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [grad, Fin.sum_univ_succ, point, coords, gen, L, vars, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply] <;> ring


theorem solve_all (u : Fin 9 → Generic) (h : ∀ i, 3 ∣ grad u i) (j : Fin 9) :
    3 ∣ u j := by
  have hd (k : Fin 3) (i j : Fin 2) : 3 ∣ L k i j u := by
    rw [← grad_formula]; exact h _
  have hv (k : Fin 3) (l : Fin 3) : 3 ∣ vars u k l := by
    apply solve
    intro r
    fin_cases r
    · have h' : (M *ᵥ vars u k) 0 = L k 0 0 u - L k 1 1 u := by
        simp only [L, mulVec, dotProduct, M, of_apply, Fin.isValue,
          cons_val_zero, ite_true,
          add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
      change (3 : Generic) ∣ (M *ᵥ vars u k) 0
      rw [h']
      exact dvd_sub (hd _ _ _) (hd _ _ _)
    · simpa [L, mulVec, dotProduct, M] using hd k 1 0
    · simpa [L, mulVec, dotProduct, M] using hd k 0 1
  have hu (k : Fin 3) : 3 ∣ u (k.castLE (by decide : 3 ≤ 9)) := by
    have hsum : 3 ∣ ∑ l : Fin 3,
        (gen l 0 0 - if l = k ∧ (0 : Fin 2) = 0 then (gen l).trace else 0) * vars u k l :=
      Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hv k l) _
    have hdiag := hd k 0 0
    rw [L, ite_eq_left rfl] at hdiag
    exact (dvd_add_left hsum).mp hdiag
  fin_cases j
  · exact hu 0
  · exact hu 1
  · exact hu 2
  · exact dvd_neg.mp (hv 0 0)
  · exact dvd_neg.mp (hv 1 1)
  · exact dvd_neg.mp (hv 2 2)
  · exact hv 0 1
  · exact hv 0 2
  · exact hv 1 2

theorem dvd_pullback_pderiv (f : Poly) (h : ∀ i : Entry, 3 ∣ pderiv i (pullback f))
    (j : Fin 9) : (3 : Generic) ∣ pullback (pderiv j f) :=
  solve_all (fun k => pullback (pderiv k f)) (fun i => by
    rw [grad, ← chain]
    exact h i) j

end Turns.Reversal.Jacobian

namespace Turns.Reversal
open MvPolynomial

/-- Descent of all partial derivatives modulo three. No hypothesis on the
Jacobian at the actual matrix triple is needed, including at singular triples. -/
theorem dvd_pderiv_coords (f : Poly) (h : ∀ i : Entry, (3 : Generic) ∣ pderiv i
    (eval₂ (Int.castRingHom Generic) (coords (gen 0) (gen 1) (gen 2)) f)) (j : Fin 9) :
    (3 : Poly) ∣ pderiv j f :=
  dvd_of_gen _ (Jacobian.dvd_pullback_pderiv f h j)

end Turns.Reversal
