import Magnetization.Counterexample

/-!
# Appendix B at order 64

In the odds coordinate the rank change is `amplitude 16 / central 64`
times the coefficient of `P = (X*(2+X))^128 * (1+X)^96` divided by
`Nat.choose 384 j`. A differential identity for `P` gives a three-term
recurrence. Integer arithmetic separates the quotient at rank 256
from every other quotient using the single threshold `193 / 10^24`.
-/

open Polynomial
noncomputable section
namespace Magnetization.Separation
namespace Order64

private def P : ℝ[X] := shape 128 96

private theorem differential :
    (2 + 3*X + X*X) * (X * derivative P) = (256 + 704*X + 352*(X*X)) * P := by
  have h := trend_shape 0 128 96 (by decide)
  norm_num [trend] at h
  have h₁ : T * shape 127 96 = P := by
    rw [P, shape, shape, ← mul_assoc, ← pow_succ']
  calc
    _ = T * (Q * derivative P) := by unfold T Q; ring
    _ = _ := by
      rw [P, h, map_ofNat, map_ofNat]
      rw [mul_add, mul_left_comm T, h₁]
      unfold P T
      ring

private theorem recurrence (k : ℕ) :
    2*((k:ℝ)+2)*P.coeff (k+2) + 3*(k+1:ℝ)*P.coeff (k+1) + k*P.coeff k =
    256*P.coeff (k+2) + 704*P.coeff (k+1) + 352*P.coeff k := by
  have h := congrArg (fun R : ℝ[X] ↦ R.coeff (k+2)) differential
  simp only [add_mul, mul_assoc, coeff_add, coeff_ofNat_mul, coeff_X_mul,
    coeff_derivative, Nat.cast_succ] at h
  cases k with
  | zero => norm_num at h ⊢; linarith only [h]
  | succ k =>
    simp only [coeff_X_mul, coeff_derivative, Nat.cast_succ] at h ⊢
    linarith only [h]

private theorem low (j : ℕ) (hj : j < 128) : P.coeff j = 0 := by
  rw [P, shape, T, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]

private theorem first : P.coeff 128 = (2^128:ℝ) := by
  rw [P, shape, T, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_eval_zero]
  simp [Q]

-- The state at rank k+1 consists of coefficients a, b at k, k+1 and
-- c = choose 384 (k+1). Check the proposed next coefficient against the
-- original equality so that truncated natural division cannot hide a gap.
private def nextCoeff (k a b : ℕ) :=
  (704*b + 352*a - (3*(k+1)*b + k*a)) / (2*(k+2-128))

private def test (k b c : ℕ) : Bool :=
  if k = 255 then decide (193*c < 10^24*b ∧ 10^24*b < 194*c)
  else decide (10^24*b < 193*c)

private def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n+1, k, a, b, c =>
    let d := nextCoeff k a b
    let e := c*(384-(k+1))/(k+2)
    test k b c &&
      decide (2*(k+2)*d + 3*(k+1)*b + k*a = 256*d + 704*b + 352*a) &&
      check n (k+1) b d e

private theorem checked : check 257 127 0 (2^128) (Nat.choose 384 128) = true := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

private def quotient (j : ℕ) := P.coeff j / (Nat.choose 384 j:ℝ)

private def Bounds (j : ℕ) : Prop :=
  if j = 256 then 193/10^24 < quotient j ∧ quotient j < 194/10^24
  else quotient j < 193/10^24

private theorem test_sound {k b c : ℕ} (hk : k+1 ≤ 384) (hb : P.coeff (k+1) = (b:ℝ))
    (hc : Nat.choose 384 (k+1) = c) (ht : test k b c = true) : Bounds (k+1) := by
  have hpos : (0:ℝ) < c := Nat.cast_pos.mpr (hc ▸ Nat.choose_pos hk)
  rw [Bounds, quotient, hb, hc]
  by_cases h : k = 255
  · rw [ite_eq_left (by omega), div_lt_div_iff₀ (by positivity) hpos,
      div_lt_div_iff₀ hpos (by positivity), mul_comm (b:ℝ)]
    rw [test, ite_eq_left h, decide_eq_true_eq] at ht
    exact_mod_cast ht
  · rw [ite_eq_right (by omega), div_lt_div_iff₀ hpos (by positivity), mul_comm (b:ℝ)]
    rw [test, ite_eq_right h, decide_eq_true_eq] at ht
    exact_mod_cast ht

private theorem next_sound {k a b d : ℕ} (hk : 127 ≤ k) (ha : P.coeff k = (a:ℝ))
    (hb : P.coeff (k+1) = (b:ℝ))
    (hd : 2*(k+2)*d + 3*(k+1)*b + k*a = 256*d + 704*b + 352*a) :
    P.coeff (k+2) = (d:ℝ) := by
  have h := recurrence k
  rw [ha, hb] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) hd
  push_cast at h'
  apply mul_left_cancel₀ (show (2*((k:ℝ)+2)-256) ≠ 0 by
    linarith [show (127:ℝ) ≤ k by exact_mod_cast hk])
  linarith only [h, h']

private theorem check_sound {n k a b c : ℕ} (hk : 127 ≤ k)
    (ha : P.coeff k = (a:ℝ)) (hb : P.coeff (k+1) = (b:ℝ))
    (hc : Nat.choose 384 (k+1) = c) (ht : check n k a b c = true)
    (j : ℕ) (h₁ : k < j) (h₂ : j ≤ k+n) (h₃ : j ≤ 384) : Bounds j := by
  induction n generalizing k a b c with
  | zero => omega
  | succ n ih =>
    rw [check] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases eq_or_ne j (k+1) with rfl | hj
    · exact test_sound h₃ hb hc ht.1.1
    · have hs := next_sound hk ha hb ht.1.2
      rw [show k+2 = k+1+1 by omega] at hs
      refine @ih (k+1) b (nextCoeff k a b) (c*(384-(k+1))/(k+2)) (by omega) hb hs
        ?_ ht.2 (by omega) (by omega)
      rw [show k+1+1 = k+2 by omega, ← hc, ← Nat.choose_succ_right_eq,
        Nat.mul_div_cancel _ (by omega)]

private theorem bounds (j : ℕ) (hj : j ≤ 384) : Bounds j := by
  rcases lt_or_ge j 128 with h | h
  · rw [Bounds, ite_eq_right (by omega), quotient, low j h, zero_div]
    positivity
  · exact @check_sound 257 127 0 (2^128) (Nat.choose 384 128) (by decide)
      (by rw [low _ (by decide), Nat.cast_zero]) (by rw [first]; norm_num) rfl checked
      j (by omega) (by omega) hj

private theorem ratio_eq : ratio 16 16 =
    (488526937079580:ℝ) / 19801165182011110939937610 := by
  have h₁ : Nat.choose 64 16 = 488526937079580 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have h₂ : Nat.choose 95 32 = 19801165182011110939937610 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  change (Nat.choose 64 16:ℝ) / Nat.choose 95 32 = _
  rw [h₁, h₂]
  norm_num

-- One unit of rounding error in the amplitude suffices for both comparisons.
private theorem scale_bounds :
    4050000000 < amplitude 16 / central 64 ∧ amplitude 16 / central 64 < 4100000000 := by
  have hc := central_pos 64
  have h := central_lower (show 0 < 64 by decide)
  norm_num at h
  have he : 0 < 10 * ratio 16 16 := by rw [ratio_eq]; norm_num
  have hl : central 64 / (10 * ratio 16 16) < amplitude 16 + 1 := Nat.lt_floor_add_one _
  have hu : amplitude 16 ≤ central 64 / (10 * ratio 16 16) := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ he, ratio_eq] at hl
  rw [le_div_iff₀ he, ratio_eq] at hu
  rw [lt_div_iff₀ hc, div_lt_iff₀ hc]
  constructor <;> linarith

private theorem column_change :
    99/1000 < normalized (fun n k ↦ base n k + perturb (n/4) k) 64 32 -
      normalized base 64 32 := by
  rw [normalized, normalized, add_div, add_sub_cancel_left]
  have he : perturb 16 32 / (central 64 * multiplicity 64 32) =
      (amplitude 16 / central 64) * ratio 16 16 := by
    rw [perturb, ite_eq_left (by decide), show 32-16 = 16 by decide,
      show (-1:ℝ)^16 = 1 by norm_num, mul_one, ratio, div_mul_div_comm]
  rw [show 64/4 = 16 by decide, he, ratio_eq]
  linarith only [scale_bounds.1]

private theorem rank_change (j : ℕ) :
    |Pairs.wang 64 j (fun k ↦ base 64 k + perturb 16 k) - Pairs.wang 64 j (base 64)| =
    amplitude 16 / central 64 * quotient j := by
  have hp : numerator 64 (perturb 16) = C (amplitude 16) * P := numerator_perturb 16
  rw [wang_eq, wang_eq, numerator_add, coeff_add, add_div, add_sub_cancel_left, hp,
    coeff_C_mul, quotient, div_mul_div_comm]
  rw [P, show 6*64 = 384 by decide]
  exact abs_of_nonneg (div_nonneg (mul_nonneg (amplitude_nonneg _) (pos_shape 128 96 j))
    (mul_nonneg (central_pos _).le (Nat.cast_nonneg _)))

end Order64

-- Keep the final comparisons from unfolding the binomial coefficient.
attribute [local irreducible] Order64.quotient

open Order64 in
/-- The order-64 illustration in Appendix B uses the perturbation before the
cutoff in `shifted`. The normalized ordinary entry increases by more than
0.099 and the absolute Bernstein change has its unique maximum at rank 256. -/
theorem order_64 :
    let raw := fun n k ↦ base n k + perturb (n/4) k
    let change := fun j ↦ |Pairs.wang 64 j (raw 64) - Pairs.wang 64 j (base 64)|
    99/1000 < normalized raw 64 32 - normalized base 64 32 ∧
    change 256 < 8/10^13 ∧
    ∀ j ≤ 384, j ≠ 256 → change j < change 256 := by
  dsimp only
  have h := bounds 256 (by decide)
  rw [Bounds, ite_eq_left rfl] at h
  obtain ⟨hl, hu⟩ := h
  have hs : 0 < amplitude 16 / central 64 := lt_trans (by norm_num) scale_bounds.1
  refine ⟨column_change, ?_, ?_⟩
  · rw [show 64/4 = 16 by decide, rank_change]
    refine (mul_lt_mul_of_pos_left hu hs).trans ?_
    linarith only [scale_bounds.2]
  · intro j hj hne
    have hj' := bounds j hj
    rw [Bounds, ite_eq_right hne] at hj'
    rw [show 64/4 = 16 by decide, rank_change, rank_change]
    exact mul_lt_mul_of_pos_left (hj'.trans hl) hs

end Magnetization.Separation
