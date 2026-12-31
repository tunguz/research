import Turns.ReversalStraightSubstituteMark
import Turns.ReversalMomentAxisLaurentEdge

/-!
# Exact leading Laurent coefficient of a marked row

Clearing a pole of order k gives a polynomial whose value at X = 1
is independent of every auxiliary power of X used to clear the row.
This allows summing the surviving coefficient contributions directly.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity
open scoped LaurentPolynomial Polynomial PowerSeries
open PowerSeries ProjectionMoments Mark ReversalMoment

def axisTop (R : Type*) [CommRing R] (j : ℤ) : R :=
  let n := if j < 0 then (-j-1).toNat else j.toNat
  ((2*n).choose n : R)

variable {R : Type*} [CommRing R]

private def Value (k : ℕ) (z : R⟦X⟧) (y : R) : Prop :=
  ∃ P : R[X], (1-X)^k*z = (↑P : R⟦X⟧) ∧ P.eval 1 = y

namespace Value
variable {k m : ℕ} {z w : R⟦X⟧} {x y : R}

private theorem zero : Value k 0 (0 : R) := ⟨0, by simp⟩

private theorem add (hz : Value k z x) (hw : Value k w y) : Value k (z+w) (x+y) := by
  obtain ⟨P,hP,he⟩ := hz
  obtain ⟨Q,hQ,hf⟩ := hw
  exact ⟨P+Q, by rw [mul_add,hP,hQ,Polynomial.coe_add], by rw [Polynomial.eval_add,he,hf]⟩

private theorem mul (hz : Value k z x) (hw : Value m w y) : Value (k+m) (z*w) (x*y) := by
  obtain ⟨P,hP,he⟩ := hz
  obtain ⟨Q,hQ,hf⟩ := hw
  exact ⟨P*Q, by rw [pow_add,mul_mul_mul_comm,hP,hQ,Polynomial.coe_mul],
    by rw [Polynomial.eval_mul,he,hf]⟩

private theorem sum {ι : Type*} {f : ι → R⟦X⟧} {g : ι → R} (s : Finset ι)
    (h : ∀ i ∈ s, Value k (f i) (g i)) :
    Value k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih (fun a ha => h _ (Finset.mem_insert_of_mem ha)))

private theorem poly (hk : 0 < k) (P : R[X]) : Value k (↑P : R⟦X⟧) 0 :=
  ⟨(1-Polynomial.X)^k*P, by simp, by simp [zero_pow hk.ne']⟩

private theorem cancel (hz : Value k (X^m*z) y) : Value k z y := by
  obtain ⟨P,hP,he⟩ := hz
  obtain ⟨Q,hQ⟩ := AtMost.cancel (n:=k) (m:=m) (z:=z) ⟨P,hP⟩
  have h : P = Polynomial.X^m * Q := by
    apply Polynomial.coe_injective R
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, ← hP, ← hQ, mul_left_comm]
  rw [h,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,one_pow,one_mul] at he
  exact ⟨Q,hQ,he⟩

private theorem axis (j : ℤ) :
    Value (AtMost.cost j) (omegaSeries R j) (axisTop R j) := by
  refine ⟨((reflected R (axisRank j)).comp (1-Polynomial.X)), ?_, ?_⟩
  · have hc : (AtMost.cost j : ℤ) + axisOrder j = 0 := by
      unfold AtMost.cost axisOrder
      split <;> omega
    rw [← expand_T_nat, ← expand_axisLaurent, ← map_mul, axisLaurent_eq, ← mul_assoc,
      ← LaurentPolynomial.T_add, hc, LaurentPolynomial.T_zero, one_mul, Decay.expand_toLaurent]
  · rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
      ← Polynomial.coeff_zero_eq_eval_zero, reflected_constant, Nat.centralBinom_eq_two_mul_choose]
    rw [axisRank, axisTop, show -1 - j = -j-1 by omega]

private theorem three (j : Fin 3 → ℤ) :
    Value (∑ i, AtMost.cost (j i)) (∏ i, omegaSeries R (j i)) (∏ i, axisTop R (j i)) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.sum_univ_three]
  exact ((axis _).mul (axis _)).mul (axis _)

private theorem factor (j : Fin 3 → ℤ) (P : R[X]) (a : ℕ)
    (h : ∑ i, AtMost.cost (j i) ≤ k+a) :
    Value k ((↑P : R⟦X⟧) * (1-X)^a * ∏ i, omegaSeries R (j i))
      (if ∑ i, AtMost.cost (j i) = k+a then P.eval 1 * ∏ i, axisTop R (j i) else 0) := by
  obtain ⟨Q,hQ,he⟩ := three (R:=R) j
  let b := k+a-∑ i, AtMost.cost (j i)
  refine ⟨P*(1-Polynomial.X)^b*Q,?_,?_⟩
  · rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, ← hQ]
    have hb : b + ∑ i, AtMost.cost (j i) = k+a := Nat.sub_add_cancel h
    calc
      _ = (↑P : R⟦X⟧) * (1-X)^(k+a) * ∏ i, omegaSeries R (j i) := by rw [pow_add]; ring
      _ = _ := by rw [← hb, pow_add]; ring
  · rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,sub_self,he]
    split
    · rename_i hu
      rw [show b = 0 by unfold b; omega, pow_zero, mul_one]
    · rename_i hu
      rw [zero_pow (show b ≠ 0 by unfold b; omega), mul_zero, zero_mul]

private theorem coeff {f : R[T;T⁻¹]} (hz : Value k (Decay.expand f) x) :
    f.coeff (-(k:ℤ)) = x := by
  obtain ⟨P,hP,he⟩ := hz
  have hf : f = LaurentPolynomial.T (-(k:ℤ))*(P.comp (1-Polynomial.X)).toLaurent := by
    apply Decay.expand_injective
    have hu : IsUnit (1-X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
    apply (hu.pow k).mul_left_cancel
    rw [←expand_T_nat,←map_mul,←map_mul,←mul_assoc,←LaurentPolynomial.T_add,add_neg_cancel,
      LaurentPolynomial.T_zero,one_mul,Decay.expand_toLaurent,Decay.reflect_twice,
      map_mul,expand_T_nat,hP]
  have hs := shifted_coeff (P.comp (1-Polynomial.X)) (-(k:ℤ)) 0
  rw [Nat.cast_zero, add_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp] at hs
  rw [hf, hs]
  simpa using he

end Value

namespace LogRow
variable {K : Type*} [NormedField K] {d : Exp} {w : K⟦X⟧} (l : LogRow d w)

theorem top {k : ℕ} (hk : 0 < k)
    (hr : ∀ t ∈ l.F.coeff.support, t.1 = d → ∑ i, AtMost.cost (t.2.2 i) ≤ k+t.2.1) :
    l.asLaurent.coeff (-(k:ℤ)) =
      ∑ t ∈ l.F.coeff.support, if t.1 = d ∧ ∑ i, AtMost.cost (t.2.2 i) = k + t.2.1
      then (l.F.coeff t).eval 1 * ∏ i, axisTop K (t.2.2 i) else 0 := by
  apply Value.coeff
  rw [l.expansion]
  apply Value.cancel (m:=l.M)
  rw [l.cleared, ← zero_add (∑ t ∈ l.F.coeff.support, if t.1 = d ∧
    ∑ i, AtMost.cost (t.2.2 i) = k+t.2.1 then (l.F.coeff t).eval 1 *
      ∏ i, axisTop K (t.2.2 i) else 0)]
  apply (Value.poly hk _).add
  apply Value.sum
  intro t ht
  by_cases he : t.1 = d
  · simp only [he, ↓reduceIte, true_and]
    exact Value.factor _ _ _ (hr t ht he)
  · simp only [he, ↓reduceIte, false_and]
    exact Value.zero

end LogRow
end Turns.Reversal.Straight.Infinity
