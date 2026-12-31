import Turns.AxisExpr

/-!
# Computable mixed-sign equations

For the mixed family the pivot equation solves for the square of the triangle
invariant. Reduce the combined exponent h+k on each summand, so multiplication
by d can be performed before the reduction. The evaluation theorem uses only
the pivot equality in the target field.
-/

namespace Turns.Axis

open MvPolynomial Var

open Finset

private theorem mixedPair (s : ℚ) (p q j : ℕ) :
    fastMoment s 0 p q j =
      ∑ l ∈ range (j+1), singleMoment s p l * singleMoment s q (j-l) := by
  rw [fastMoment_eq, jointMoment]
  simp only [↓reduceIte]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos j))]
  · simp [show singleMoment s 0 0 = 1 by simp [singleMoment]]
  · intro i _ hi
    simp [show singleMoment s 0 i = 0 by simp [singleMoment, hi]]

private theorem mixedSingle (s : ℚ) (k j : ℕ) :
    fastMoment s 0 0 k j = singleMoment s k j := by
  rw [mixedPair, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos j))]
  · simp [show singleMoment s 0 0 = 1 by simp [singleMoment]]
  · intro i _ hi
    simp [show singleMoment s 0 i = 0 by simp [singleMoment, hi]]

/-- Convolve one axis with the equal-sign pair. Both factors reuse the
uniform integer evaluator and its odd-power cancellation for negative signs. -/
def mixedMoment (s : ℚ) (k₁ k₂ k₃ j : ℕ) : ℚ :=
  ((List.range (j+1)).map fun i =>
    if 2*i < k₁ ∨ 2*(j-i) < k₂+k₃ then 0 else
    let p := fastMoment s 0 0 k₁ i
    if p = 0 then 0 else p * fastMoment (-s) 0 k₂ k₃ (j-i)).sum

theorem mixedMoment_eq (s : ℚ) (k₁ k₂ k₃ j : ℕ) :
    mixedMoment s k₁ k₂ k₃ j = jointMoment .mixed s k₁ k₂ k₃ j := by
  rw [mixedMoment, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  trans ∑ i ∈ range (j+1), singleMoment s k₁ i * fastMoment (-s) 0 k₂ k₃ (j-i)
  · apply sum_congr rfl
    intro i _
    simp only [mixedSingle]
    split
    · rcases ‹_ ∨ _› with h | h
      · rw [singleMoment_short s h, zero_mul]
      · rw [fastMoment_eq, jointMoment_short _ _ (by omega), mul_zero]
    split <;> simp_all
  · simp only [jointMoment, mixedPair, show Pattern.mixed ≠ .uniform by decide, ↓reduceIte,
      Finset.mul_sum, mul_assoc]


namespace Expr

/-- Fourth coefficient for signs (s,-s,-s). -/
def mixedFourth : Expr :=
  .mul (.neg (.const 2)) (.add (.sub (.pow (.var x) 2) (.pow (.var y) 2))
    (.mul (.const 2) (.var z)))

/-- The sixth coefficient with the term in d² removed. -/
def mixedSixth (s : ℚ) : Expr :=
  .sub (.mul (.mul (.const 2) (.pow (.var a) 2)) mixedFourth)
    (.mul (.const s) (.mul (.mul (.const 16) (.var x)) (.var z)))

/-- Replacement for d² after solving the sixth equation. -/
def mixedPivot (s : ℚ) : Expr :=
  .mul (.const (pivotScale .mixed s)⁻¹)
    (.sub (mixedSixth s) (.mul (.mul (.const (22/3)) (.var H)) mixedFourth))

theorem eval_mixedFourth : mixedFourth.eval = fourth .mixed := by
  simp [mixedFourth, eval, fourth, obstruction, map_ofNat]

theorem eval_mixedSixth (s : ℚ) : (mixedSixth s).eval = sixthRest .mixed s := by
  simp [mixedSixth, eval, eval_mixedFourth, sixthRest, map_ofNat]

theorem eval_mixedPivot (s : ℚ) : (mixedPivot s).eval = replacement .mixed s := by
  simp [mixedPivot, eval, eval_mixedFourth, eval_mixedSixth, replacement]

/-- Power sums on the two interchangeable letters. -/
def mixedPower : ℕ → Expr
  | 0 => .const 2
  | 1 => .var y
  | n+2 => .sub (.mul (.var y) (mixedPower (n+1))) (.mul (.var z) (mixedPower n))

theorem eval_mixedPower (n : ℕ) : (mixedPower n).eval = powerTwo n := by
  induction n using powerTwo.induct with
  | case1 | case2 => simp [mixedPower, eval, powerTwo, map_ofNat]
  | case3 n h₁ h₂ => rw [mixedPower, powerTwo]; simp only [eval, h₁, h₂]

def mixedOrbit (u v w : ℕ) : Expr :=
  .mul (.mul (.mul (.const (if v = w then 1/2 else 1)) (.pow (.var x) u))
    (.pow (.var z) w)) (mixedPower (v-w))

theorem eval_mixedOrbit (u v w : ℕ) :
    (mixedOrbit u v w).eval = orbitSum .mixed u v w := by
  simp only [mixedOrbit, eval, eval_mixedPower, orbitSum]

/-- Keep only the parity of the exponent of d. -/
def reduceD (s : ℚ) (m : ℕ) : Expr :=
  .mul (.pow (.var d) (m%2)) (.pow (mixedPivot s) (m/2))

variable {K : Type*} [Field K] [CharZero K]

theorem eval_reduceD (s : ℚ) (m : ℕ) (v : Var → K)
    (hv : aeval v (pivotTerm .mixed) = aeval v (replacement .mixed s)) :
    aeval v (reduceD s m).eval = v d ^ m := by
  simp only [reduceD, eval, eval_mixedPivot, map_mul, map_pow, aeval_X, ← hv, pivotTerm]
  rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- Reduced grouped logarithm multiplied by dᵏ. The zero moment branch avoids
expanding any polynomial factors for a vanishing summand. -/
def mixedGrouped (s : ℚ) (n k : ℕ) : Expr :=
  sumRange (n/2+1) fun u =>
  sumRange (n/2-u+1) fun v =>
  sumRange (min v (n/2-u-v)+1) fun w =>
  sumRange ((n-2*(u+v+w))/3+1) fun h =>
    let m := u+v+w+h
    if m = 0 then .const 0 else
    let c := mixedMoment s (v+w+h) (w+u+h) (u+v+h) (n/2)
    if c = 0 then .const 0 else
    let f := -c * (m-1).factorial /
      ((u.factorial : ℚ) * v.factorial * w.factorial * h.factorial)
    .mul (.mul (.mul (.const f) (.pow (.var a) (n-2*m-h))) (reduceD s (h+k)))
      (mixedOrbit u v w)

theorem eval_mixedGrouped (s : ℚ) (n k : ℕ) (v : Var → K)
    (hv : aeval v (pivotTerm .mixed) = aeval v (replacement .mixed s)) :
    aeval v (mixedGrouped s n k).eval = v d ^ k * aeval v (groupedLog .mixed s n) := by
  simp only [mixedGrouped, eval_sumRange, groupedLog, map_sum, Finset.mul_sum,
    reduceCtorEq, ↓reduceIte, mixedMoment_eq]
  iterate 4
    apply Finset.sum_congr rfl
    intro i _
  split
  · simp [eval]
  split
  · simp_all only [neg_zero, zero_mul, zero_div, map_zero, eval, mul_zero]
  · simp only [eval, eval_mixedOrbit, map_mul, eval_reduceD s _ v hv, map_pow, aeval_X]
    rw [pow_add (v d)]
    ring

/-- Closed forms in orders four and six retain the same exponent convention. -/
def mixedLog (s : ℚ) (n k : ℕ) : Expr :=
  if n = 4 then .mul (reduceD s k) mixedFourth
  else if n = 6 then .sub (.mul (reduceD s k) (mixedSixth s))
    (.mul (.const (pivotScale .mixed s)) (reduceD s (k+2)))
  else mixedGrouped s n k

theorem eval_mixedLog (s : ℚ) (n k : ℕ) (v : Var → K)
    (hv : aeval v (pivotTerm .mixed) = aeval v (replacement .mixed s)) :
    aeval v (mixedLog s n k).eval = v d ^ k * aeval v (axisLog .mixed s n) := by
  unfold mixedLog axisLog
  split
  · rw [eval, map_mul, eval_reduceD s k v hv, eval_mixedFourth]
  split
  · simp only [eval, eval_mixedSixth, map_mul, map_sub, eval_reduceD s _ v hv, pivotTerm,
      map_pow, aeval_X]
    rw [pow_add]
    ring
  · exact eval_mixedGrouped s n k v hv

end Expr

/-- Polynomial representative of dᵏ times the nth mixed-sign equation, reduced
to degree at most one in d. The checker uses k = 0 and k = 1. -/
def mixedExpr (s : ℚ) (n k : ℕ) : Expr :=
  .sub (Expr.mixedLog s n k) (.mul (Expr.reduceD s k)
    (.mul (.mul (.const (axisPressure n / 3)) (.pow (.var H) (n/2-2))) Expr.mixedFourth))

/-- Evaluation is unchanged after the pivot substitution. This also covers
d = 0, arbitrary k, and the two low orders. -/
theorem eval_mixedExpr {K : Type*} [Field K] [CharZero K]
    (s : ℚ) (n k : ℕ) (v : Var → K)
    (hv : aeval v (pivotTerm .mixed) = aeval v (replacement .mixed s)) :
    aeval v (mixedExpr s n k).eval = v .d ^ k * aeval v (equation .mixed s n) := by
  simp only [mixedExpr, Expr.eval, equation, map_sub, map_mul, Expr.eval_mixedFourth,
    Expr.eval_mixedLog s n k v hv, Expr.eval_reduceD s k v hv]
  rw [mul_sub]


end Turns.Axis
