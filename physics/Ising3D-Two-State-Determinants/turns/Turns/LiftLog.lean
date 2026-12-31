import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.NormNum

/-!
# Dominance for logarithmic coefficients

For an even series with constant term one and no quadratic term, index the
nontrivial coefficients by degrees `2*i + 4`. The recurrence `t U' = 4 t L' U`
defines a polynomial change of coordinates from the coefficients of `U` to
those of `L = log(U) / 4`. Its inverse exists at every finite order.
-/

noncomputable section
namespace Turns.Lift

open MvPolynomial

variable {n : ℕ} {K : Type*} [Field K]

/-- Coefficient of degree `2*i + 4` in the logarithmic derivative identity. -/
def LogRec (U L : Fin n → K) (i : Fin n) : Prop :=
  (2 * i.val + 4 : K) * U i = (2 * i.val + 4 : K) * 4 * L i +
    ∑ j : Fin n, if _h : j.val + 2 ≤ i.val then
      (2 * j.val + 4 : K) * 4 * L j * U ⟨i.val - (j.val + 2), by omega⟩ else 0

/-- Polynomial extracting the coefficient of `log(U)/4` from those of `U`. -/
private def toLog (i : Fin n) : MvPolynomial (Fin n) K :=
  C (((2 * i.val + 4 : K) * 4)⁻¹) * (C (2 * i.val + 4 : K) * X i -
    ∑ j : Fin n, if _h : j.val + 2 ≤ i.val then
      C ((2 * j.val + 4 : K) * 4) * toLog j * X ⟨i.val - (j.val + 2), by omega⟩ else 0)
termination_by i.val
decreasing_by omega

/-- The inverse transformation can be solved directly in the target field. -/
private def toUnit (L : Fin n → K) (i : Fin n) : K :=
  (2 * i.val + 4 : K)⁻¹ * ((2 * i.val + 4 : K) * 4 * L i +
    ∑ j : Fin n, if _h : j.val + 2 ≤ i.val then
      (2 * j.val + 4 : K) * 4 * L j * toUnit L ⟨i.val - (j.val + 2), by omega⟩ else 0)
termination_by i.val
decreasing_by omega

variable [CharZero K]

private theorem degree_ne_zero (i : Fin n) : (2 * i.val + 4 : K) ≠ 0 := by
  exact_mod_cast (show 2 * i.val + 4 ≠ 0 by omega)

private theorem toUnit_logRec (L : Fin n → K) (i : Fin n) : LogRec (toUnit L) L i := by
  rw [LogRec, toUnit, mul_inv_cancel_left₀ (degree_ne_zero i)]

private theorem eval_toLog (U L : Fin n → K) (h : ∀ i, LogRec U L i) (i : Fin n) :
    eval U (toLog i) = L i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [toLog, map_mul, eval_C, map_sub, map_mul, eval_C, eval_X, map_sum]
    have hi := h i
    unfold LogRec at hi
    rw [hi]
    have hs : (∑ j : Fin n, eval U (if _h : j.val + 2 ≤ i.val then
        C ((2 * j.val + 4 : K) * 4) * toLog j * X ⟨i.val - (j.val + 2), by omega⟩ else 0)) =
        ∑ j : Fin n, if _h : j.val + 2 ≤ i.val then
        (2 * j.val + 4 : K) * 4 * L j * U ⟨i.val - (j.val + 2), by omega⟩ else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split
      · rw [map_mul, map_mul, eval_C, eval_X, ih j (by omega)]
      · exact map_zero _
    rw [hs, add_sub_cancel_right, inv_mul_cancel_left₀ (mul_ne_zero (degree_ne_zero i)
      (by norm_num))]

/-- Matching finite unit coefficients suffices to match all the corresponding
scaled logarithmic coefficients. -/
theorem logRec_unique {U U' L L' : Fin n → K} (hU : U = U')
    (h : ∀ i, LogRec U L i) (h' : ∀ i, LogRec U' L' i) : L = L' := by
  subst U'
  funext i
  exact (eval_toLog U L h i).symm.trans (eval_toLog U L' h' i)

private theorem eval_subst_toLog (U L : Fin n → K) (h : ∀ i, LogRec U L i)
    (P : MvPolynomial (Fin n) K) :
    eval U (aeval toLog P) = eval L P := by
  change aeval U (aeval toLog P) = aeval L P
  rw [comp_aeval_apply]
  have hUL : (fun i => aeval U (toLog i)) = L := funext (eval_toLog U L h)
  rw [hUL]

/-- Dominance of the finite set of integral coefficients of the exponential
implies dominance of the corresponding coefficients of the scaled logarithm. -/
theorem dominant_log {σ : Type*} (U L : σ → Fin n → K)
    (hU : ∀ P : MvPolynomial (Fin n) K, (∀ x, eval (U x) P = 0) → P = 0)
    (hrec : ∀ x i, LogRec (U x) (L x) i)
    (P : MvPolynomial (Fin n) K) (hP : ∀ x, eval (L x) P = 0) : P = 0 := by
  have hs : aeval (toLog (K := K)) P = 0 := by
    apply hU
    intro x
    rw [eval_subst_toLog _ _ (hrec x), hP]
  apply MvPolynomial.funext
  intro y
  rw [← eval_subst_toLog _ _ (toUnit_logRec y), hs, map_zero, map_zero]

/-- Restrict the logarithmic derivative recurrence to the nontrivial even degrees. -/
theorem logRec_of_full {n : ℕ} {K : Type*} [Field K] (U L : ℕ → K)
    (hU : U 0 = 1) (hLodd : ∀ k, k % 2 = 1 → L k = 0)
    (hL2 : L 2 = 0) (hU2 : U 2 = 0)
    (hrec : ∀ m, ((m+1 : ℕ) : K) * U (m+1) =
      ∑ k ∈ Finset.range (m+1), ((k+1 : ℕ) : K) * 4 * L (k+1) * U (m-k))
    (i : Fin n) : LogRec (fun i => U (2*i.val+4)) (fun i => L (2*i.val+4)) i := by
  let a : Fin n → K := fun j =>
    if _h : j.val + 2 ≤ i.val then
      (2*j.val+4 : K) * 4 * L (2*j.val+4) * U (2*(i.val-(j.val+2))+4)
    else 0
  let b : ℕ → K := fun k => ((k+1 : ℕ) : K) * 4 * L (k+1) * U (2*i.val+3-k)
  have hab (j : Fin n) (h : j.val + 2 ≤ i.val) : a j = b (2*j.val+3) := by
    unfold a b
    rw [dite_eq_left h, show 2*i.val+3-(2*j.val+3) = 2*(i.val-(j.val+2))+4 by omega,
      show 2*j.val+3+1 = 2*j.val+4 by omega, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ofNat]
  have hs : ∑ j, a j = ∑ k ∈ Finset.range (2*i.val+3), b k := by
    have hle (j : Fin n) (hj : a j ≠ 0) : j.val + 2 ≤ i.val := by
      by_contra h
      exact hj (dite_eq_right h)
    refine Finset.sum_bij_ne_zero (fun j _ _ => 2*j.val+3) ?_ ?_ ?_ ?_
    · intro j _ hj
      specialize hle j hj
      rw [Finset.mem_range]
      omega
    · intro j _ _ k _ _ he
      exact Fin.ext (by omega)
    · intro k hk hb
      rw [Finset.mem_range] at hk
      have hpar : (k+1) % 2 ≠ 1 := by
        intro ho
        exact hb (by unfold b; rw [hLodd _ ho, mul_zero, zero_mul])
      have hne : k + 1 ≠ 2 := by
        intro he
        exact hb (by unfold b; rw [he, hL2, mul_zero, zero_mul])
      have hgap : 2*i.val+3-k ≠ 2 := by
        intro he
        exact hb (by unfold b; rw [he, hU2, mul_zero])
      let j : Fin n := ⟨(k-3)/2, by omega⟩
      have hj : j.val + 2 ≤ i.val := by unfold j; dsimp; omega
      have he : 2*j.val+3 = k := by unfold j; dsimp; omega
      exact ⟨j, Finset.mem_univ _, by rw [hab j hj, he]; exact hb, he⟩
    · exact fun j _ hj => hab j (hle j hj)
  have he := hrec (2*i.val+3)
  rw [Finset.sum_range_succ, Nat.sub_self, hU, mul_one,
    add_comm (∑ k ∈ Finset.range (2*i.val+3), b k),
    show 2*i.val+3+1 = 2*i.val+4 by omega, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_ofNat] at he
  change (2*i.val+4 : K) * U (2*i.val+4) =
    (2*i.val+4 : K) * 4 * L (2*i.val+4) + ∑ j, a j
  rw [hs]
  exact he

end Turns.Lift

