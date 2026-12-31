import Ising.Shared.Foundations.Prelude

/-!
# Comparison of the transverse frequency parameter with the norm

After taking a Fourier coefficient in one coordinate, the decay exponent
is the inverse hyperbolic cosine of one plus the transverse energy.
-/

namespace Magnetization.Fourier

/-- On the range of the transverse energy, `sinh a` is at most linear in `a`. -/
private theorem sinh_le_ten_mul {a : ℝ} (ha : 0 ≤ a) (hc : Real.cosh a ≤ 5) :
    Real.sinh a ≤ 10 * a := by
  have hexp : Real.exp a ≤ 10 := by
    rw [← Real.cosh_add_sinh]
    linarith [Real.sinh_lt_cosh a]
  have hlog := Real.one_sub_inv_le_log_of_pos (Real.exp_pos a)
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (Real.exp_pos a).le
  rw [mul_sub, mul_one, mul_inv_cancel₀ (Real.exp_pos a).ne'] at hmul
  linarith only [hmul, mul_le_mul_of_nonneg_right hexp ha, Real.one_le_cosh a,
    Real.cosh_add_sinh a]

/-- The parameter in the one-dimensional Green coefficient is bounded below
by a fixed positive multiple of the sup norm of the two remaining frequencies. -/
theorem green_cosh :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Fin 2 → ℝ, ‖y‖ ≤ Real.pi → y ≠ 0 →
      ∃ a : ℝ, 0 < a ∧
        Real.cosh a = 1 + (1 - Real.cos (y 0)) + (1 - Real.cos (y 1)) ∧ c * ‖y‖ ≤ a := by
  refine ⟨1 / 20, by norm_num, ?_⟩
  intro y hy hy0
  let E := 1 + (1 - Real.cos (y 0)) + (1 - Real.cos (y 1))
  have hE : 1 ≤ E := by
    dsimp [E]
    linarith [Real.cos_le_one (y 0), Real.cos_le_one (y 1)]
  let a := Real.arcosh E
  have ha : 0 ≤ a := Real.arcosh_nonneg hE
  have hc : Real.cosh a = E := Real.cosh_arcosh hE
  have hnorm : ‖y‖ ≤ 2 * Real.sinh a := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num)
      (Real.sinh_nonneg_iff.mpr ha))).mpr ?_
    intro i
    have hi : |y i| ≤ Real.pi := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm y i).trans hy
    have hk : 1 / 8 ≤ 2 / Real.pi ^ 2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hcoord : 1 - Real.cos (y i) ≤ Real.cosh a - 1 := by
      rw [hc]
      dsimp [E]
      fin_cases i <;> simp <;> linarith [Real.cos_le_one (y 0), Real.cos_le_one (y 1)]
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr ha))
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sinh_sq]
    linarith only [hcoord, Real.cos_le_one_sub_mul_cos_sq hi,
      mul_le_mul_of_nonneg_right hk (sq_nonneg (y i)), sq_nonneg (Real.cosh a - 1)]
  have hu : Real.cosh a ≤ 5 := by
    rw [hc]
    dsimp [E]
    linarith [Real.neg_one_le_cos (y 0), Real.neg_one_le_cos (y 1)]
  have h : 1 / 20 * ‖y‖ ≤ a := by linarith [sinh_le_ten_mul ha hu]
  exact ⟨a, lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr hy0)) h, hc, h⟩

/-- Full two-sided comparison in the transverse square. Only the
lower estimate is needed for inverse-distance decay. -/
theorem green_cosh_comparable :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Fin 2 → ℝ, ‖y‖ ≤ Real.pi → y ≠ 0 →
      ∃ a : ℝ, 0 < a ∧
        Real.cosh a = 1 + (1 - Real.cos (y 0)) + (1 - Real.cos (y 1)) ∧
        c * ‖y‖ ≤ a ∧ a ≤ 3 * ‖y‖ := by
  obtain ⟨c,hc,hl⟩ := green_cosh
  refine ⟨c,hc,fun y hy hn => ?_⟩
  obtain ⟨a,ha,he,hd⟩ := hl y hy hn
  refine ⟨a,ha,he,hd,(Real.self_le_sinh_iff.mpr ha.le).trans ?_⟩
  have hb (i : Fin 2) : 1 - Real.cos (y i) ≤ ‖y‖ ^ 2 / 2 := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
    rw [Real.norm_eq_abs, sq_abs] at hs
    linarith only [hs, Real.one_sub_sq_div_two_le_cos (x := y i)]
  have hu : Real.cosh a ≤ 5 := by
    linarith [Real.neg_one_le_cos (y 0), Real.neg_one_le_cos (y 1)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sinh_sq, mul_pow]
  have hx := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (Real.one_le_cosh a))
  nlinarith only [hx, he, hb 0, hb 1, sq_nonneg ‖y‖]

end Magnetization.Fourier
