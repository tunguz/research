import Turns.ReversalStraightTaylorRaw
import Turns.ReversalStraightTaylorInactive

/-!
# Specializing all-active windows to a mixed chart

A passive axis replaces the formal phase V by 1+a−w and its inverse Z
by the N-term geometric expansion in w−a. The raw determinant depends
on a site only through w and z, so this specialization is exact.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open MvPolynomial Tensor
open scoped LaurentPolynomial

variable (K : Type*) [CommRing K]

def inactiveVar (m N : ℕ) (i : Fin 16) : Ring K :=
  if h : i.val < 10 then X i
  else if h' : i.val < 13 then
    let j : Fin 3 := ⟨i.val-10,by omega⟩
    if j.val < m then X i else 1 + X 5 * X 6 - X (wi j) * X 6
  else
    let j : Fin 3 := ⟨i.val-13,by omega⟩
    if j.val < m then X i else geom (X (wi j) * X 6 - X 5 * X 6) N

def inactiveSub (m N : ℕ) : Ring K →+* Ring K :=
  eval₂Hom C (inactiveVar K m N)

/-- Inserting a bivariate wave polynomial at one axis. -/
def inactiveEval (j : Fin 3) : MvPolynomial (Fin 2) K →+* Ring K :=
  eval₂Hom (C.comp LaurentPolynomial.C) ![X 5 * X 6, X (wi j) * X 6]

def flatIndex (j : Fin 3) (r : Fin 2 →₀ ℕ) : Index :=
  Finsupp.single 5 (r 0) + Finsupp.single 6 (r 0 + r 1) + Finsupp.single (wi j) (r 1)

def flatActive (u : Index) (j : Fin 3) : Index :=
  Finsupp.single (vi j) (u (vi j)) + Finsupp.single (zi j) (u (zi j))

def flatBase (u : Index) : Index := u.filter (fun i => i.val < 7)

def flatAxis (m N : ℕ) (u : Index) (j : Fin 3) : Ring K :=
  if j.val < m then X (vi j) ^ u (vi j) * X (zi j) ^ u (zi j)
  else inactiveEval K j (inactivePoly K (u (vi j)) (u (zi j)) N)

theorem inactiveEval_monomial (j : Fin 3) (r : Fin 2 →₀ ℕ) (a : K) :
    inactiveEval K j (monomial r a) = monomial (flatIndex j r) (LaurentPolynomial.C a) := by
  rw [inactiveEval, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change C (LaurentPolynomial.C a) * ((X 5 * X 6) ^ r 0 * (X (wi j) * X 6) ^ r 1) = _
  rw [mul_pow, mul_pow, mul_comm (X (wi j) ^ r 1), ← mul_assoc (X 5 ^ r 0 * X 6 ^ r 0),
    mul_assoc (X 5 ^ r 0),
    ← pow_add]
  simp only [X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, mul_one, flatIndex]

theorem flatAxis_active (m N : ℕ) (u : Index) (j : Fin 3) (hj : j.val < m) :
    flatAxis K m N u j = monomial (flatActive u j) 1 := by
  rw [flatAxis, ite_eq_left hj, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    mul_one, flatActive]

theorem inactiveSub_C (m N : ℕ) (a : K[T;T⁻¹]) : inactiveSub K m N (C a) = C a :=
  eval₂Hom_C _ _ _

theorem inactiveSub_X (m N : ℕ) (i : Fin 16) (hi : i.val < 10) :
    inactiveSub K m N (X i) = X i := by
  rw [inactiveSub,eval₂Hom_X',inactiveVar,dite_eq_left hi]

theorem inactiveSub_wi (m N : ℕ) (j : Fin 3) :
    inactiveSub K m N (X (wi j)) = X (wi j) :=
  inactiveSub_X _ _ _ _ (by simp only [wi]; omega)

theorem inactiveVar_vi (m N : ℕ) (j : Fin 3) :
    inactiveVar K m N (vi j) =
      if j.val < m then X (vi j) else 1 + X 5 * X 6 - X (wi j) * X 6 := by
  fin_cases j <;> rfl

theorem inactiveVar_zi (m N : ℕ) (j : Fin 3) :
    inactiveVar K m N (zi j) =
      if j.val < m then X (zi j) else geom (X (wi j) * X 6 - X 5 * X 6) N := by
  fin_cases j <;> rfl

theorem inactiveSub_vi (m N : ℕ) (j : Fin 3) :
    inactiveSub K m N (X (vi j)) =
      if j.val < m then X (vi j) else 1 + X 5 * X 6 - X (wi j) * X 6 := by
  rw [inactiveSub,eval₂Hom_X',inactiveVar_vi]

theorem inactiveSub_zi (m N : ℕ) (j : Fin 3) :
    inactiveSub K m N (X (zi j)) =
      if j.val < m then X (zi j) else geom (X (wi j) * X 6 - X 5 * X 6) N := by
  rw [inactiveSub,eval₂Hom_X',inactiveVar_zi]

theorem inactiveSub_w (m N : ℕ) (j : Fin 3) :
    inactiveSub K m N (axis K 3 N j).w = (axis K m N j).w := by
  have h3 : j.val < 3 := j.isLt
  by_cases hj : j.val < m <;>
    simp (disch := decide) only [axis, h3, hj, ↓reduceIte, data, map_sub, map_add, map_one,
      map_mul, inactiveSub_vi, inactiveSub_X, sub_sub_cancel]

theorem inactiveSub_z (m N : ℕ) (j : Fin 3) :
    inactiveSub K m N (axis K 3 N j).z = (axis K m N j).z := by
  have h3 : j.val < 3 := j.isLt
  by_cases hj : j.val < m <;>
    simp only [axis, h3, hj, ↓reduceIte, data, inactiveSub_zi]

theorem inactiveSub_raw (m N : ℕ) : inactiveSub K m N (raw K 3 N) = raw K m N := by
  have hh (j : Fin 3) : inactiveSub K m N (rawH (data K) (axis K 3 N j) (C (Y K))) =
      rawH (data K) (axis K m N j) (C (Y K)) := by
    simp (disch := decide) only [rawH, phase, data, map_sub, map_add, map_mul, map_pow,
      map_one, map_ofNat, inactiveSub_C, inactiveSub_w, inactiveSub_z, inactiveSub_X]
  have hf (j : Fin 3) : inactiveSub K m N (rawF (data K) (axis K 3 N j) (C (Y K))) =
      rawF (data K) (axis K m N j) (C (Y K)) := by
    simp (disch := decide) only [rawF, phase, data, map_sub, map_add, map_mul, map_pow,
      map_one, map_ofNat, inactiveSub_C, inactiveSub_w, inactiveSub_z, inactiveSub_X]
  have hc (j k : Fin 3) :
      inactiveSub K m N (rawPair (data K) (axis K 3 N j) (axis K 3 N k) (C (Y K))) =
      rawPair (data K) (axis K m N j) (axis K m N k) (C (Y K)) := by
    simp (disch := decide) only [rawPair, data, map_sub, map_mul, map_pow, map_one,
      inactiveSub_C, inactiveSub_w, inactiveSub_z, inactiveSub_X]
  simp only [raw, tri, map_sub, map_add, map_mul, map_neg, map_ofNat, hh, hf, hc]

theorem inactiveSub_rawLog [Algebra ℚ K] (m N : ℕ) :
    inactiveSub K m N (rawLog K 3 N) = rawLog K m N := by
  simp only [rawLog, map_sum, map_mul, map_sub, map_one, map_pow, inactiveSub_C, inactiveSub_raw]

theorem flatAxis_eq (m N : ℕ) (u : Index) (j : Fin 3) :
    flatAxis K m N u j = inactiveVar K m N (vi j) ^ u (vi j) *
      inactiveVar K m N (zi j) ^ u (zi j) := by
  rw [inactiveVar_vi, inactiveVar_zi, flatAxis]
  split
  · rfl
  · simp only [inactiveEval, inactivePoly, map_mul, map_pow, map_sub, map_add, map_one,
      eval₂Hom_X', map_sum]
    rfl

private theorem splitFlatVars {A : Type*} [CommMonoid A] (f : Fin 16 → A) :
    ∏ i, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 *
      (∏ j, f (wi j)) * ((∏ j, f (vi j)) * (∏ j, f (zi j))) := by
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one, mul_assoc]
  rfl

theorem flatBase_apply (u : Index) (i : Fin 16) :
    flatBase u i = if i.val < 7 then u i else 0 :=
  Finsupp.filter_apply _ _ _

theorem inactiveSub_monomial (m N : ℕ) (u : Index) (a : K[T;T⁻¹]) (hu : ∀ j, u (wi j) = 0) :
    inactiveSub K m N (monomial u a) = monomial (flatBase u) a * ∏ j, flatAxis K m N u j := by
  have hw (j : Fin 3) : flatBase u (wi j) = 0 := by
    rw [flatBase_apply, ite_eq_right (by simp [wi])]
  have hv (j : Fin 3) : flatBase u (vi j) = 0 := by
    rw [flatBase_apply, ite_eq_right (by simp only [vi]; omega)]
  have hz (j : Fin 3) : flatBase u (zi j) = 0 := by
    rw [flatBase_apply, ite_eq_right (by simp only [zi]; omega)]
  rw [inactiveSub, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), splitFlatVars,
    monomial_eq, Finsupp.prod_fintype _ _ (by simp), splitFlatVars]
  simp only [hu, hw, hv, hz, pow_zero, Finset.prod_const_one, mul_one, flatAxis_eq,
    Finset.prod_mul_distrib, mul_assoc]
  rfl

end Turns.Reversal.Straight.Infinity.Jet
