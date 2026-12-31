import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leading principal coefficients for the cyclic family

Section 5 of `research/directional_turns/cyclic.md`. We use the norm on an
ultrametric field above three. The comparison `m₀ ≥ 4g/3` becomes
`(max ‖α‖ ‖κ‖)^3 ≤ ‖γ‖^4`, which also covers zero parameters.

The input is three vanishing principal coefficients, expressed as their
explicit leading polynomials plus convergent series of integral monomials
with specified weights. We prove the strict estimates on the sums directly
from these conditions, without assuming a discrete value group.
-/

namespace Turns.Leading

open IsUltrametricDist

variable {K : Type*} [NormedField K]

/-- Minimum-weight part of the first pole, with the slow parameters zero. -/
def quadratic (α κ : K) : K :=
  (α - 4 * κ) ^ 2 + (2 * κ) ^ 2

/-- Minimum-weight part of the second pole. -/
def cubic (α κ : K) : K :=
  2 * ((α - 4 * κ) ^ 3 + 3 * ((α - 4 * κ) * (2 * κ) ^ 2))

theorem quadratic_eq (α κ : K) :
    quadratic α κ = α ^ 2 - 8 * α * κ + 20 * κ ^ 2 := by
  unfold quadratic
  ring

theorem cubic_eq (α κ : K) :
    cubic α κ = 2 * (α ^ 3 - 12 * α ^ 2 * κ + 60 * α * κ ^ 2 - 112 * κ ^ 3) := by
  unfold cubic
  ring

variable [IsUltrametricDist K]

/-- An integer of the form `3n - 1` is a unit in the valuation ring. -/
private theorem norm_three_mul_sub_one (h₃ : ‖(3 : K)‖ < 1) (n : ℕ) :
    ‖(3 : K) * n - 1‖ = 1 := by
  have h : ‖(3 : K) * n‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K n)).trans_lt h₃
  have h' : ‖(3 : K) * n‖ < ‖(-1 : K)‖ := by simpa using h
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm h'.ne, max_eq_right h'.le,
    norm_neg, norm_one]

theorem norm_two (h₃ : ‖(3 : K)‖ < 1) : ‖(2 : K)‖ = 1 := by
  convert norm_three_mul_sub_one h₃ 1 using 2
  norm_num

/-- The alternating two-axis coefficient survives reduction at three. -/
theorem norm_980 (h₃ : ‖(3 : K)‖ < 1) : ‖(980 : K)‖ = 1 := by
  convert norm_three_mul_sub_one h₃ 327 using 2
  norm_num

private theorem norm_sub_lt {x y : K} {t : ℝ} (hx : ‖x‖ < t) (hy : ‖y‖ < t) :
    ‖x - y‖ < t := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans_lt (max_lt hx (by rwa [norm_neg]))

/-- Norm version of the fact that the two initial forms have no common
projective zero in the residue field. -/
theorem initial_forms {α κ : K} (h₃ : ‖(3 : K)‖ < 1)
    (hq : ‖quadratic α κ‖ < (max ‖α‖ ‖κ‖) ^ 2)
    (hc : ‖cubic α κ‖ < (max ‖α‖ ‖κ‖) ^ 3) : False := by
  let b := max ‖α‖ ‖κ‖
  let x := α - 4 * κ
  let y := 2 * κ
  have hb : 0 ≤ b := (norm_nonneg α).trans (le_max_left _ _)
  have hp : 0 < b ^ 3 := (norm_nonneg _).trans_lt hc
  have hy : ‖y‖ = ‖κ‖ := by rw [show y = 2 * κ from rfl, norm_mul, norm_two h₃, one_mul]
  have h4 : ‖4 * κ‖ ≤ ‖κ‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using norm_natCast_le_one K 4)
  have hx : ‖x‖ ≤ b := by
    unfold x
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le_max le_rfl (by rwa [norm_neg]))
  have hxy : ‖x * y ^ 2‖ ≤ b ^ 3 := by
    rw [norm_mul, norm_pow, hy, show b ^ 3 = b * b ^ 2 by ring]
    exact mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
      (sq_nonneg _) hb
  have hsmall : ‖3 * (x * y ^ 2)‖ < b ^ 3 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hxy (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hp h₃)
  change ‖2 * (x ^ 3 + 3 * (x * y ^ 2))‖ < b ^ 3 at hc
  rw [norm_mul, norm_two h₃, one_mul] at hc
  have hx' : ‖x‖ < b := by
    have h := norm_sub_lt hc hsmall
    rw [add_sub_cancel_right, norm_pow] at h
    exact lt_of_pow_lt_pow_left₀ 3 hb h
  have hk : ‖κ‖ < b := by
    change ‖x ^ 2 + y ^ 2‖ < b ^ 2 at hq
    have h := norm_sub_lt hq (show ‖x ^ 2‖ < b ^ 2 by
      rw [norm_pow]
      exact pow_lt_pow_left₀ hx' (norm_nonneg _) (by decide))
    rw [add_sub_cancel_left, norm_pow, hy] at h
    exact lt_of_pow_lt_pow_left₀ 2 hb h
  have ha : ‖α‖ < b := by
    calc
      ‖α‖ = ‖x + 4 * κ‖ := by rw [show x = α - 4 * κ from rfl, sub_add_cancel]
      _ ≤ max ‖x‖ ‖4 * κ‖ := norm_add_le_max _ _
      _ < b := max_lt hx' (h4.trans_lt hk)
  exact (lt_irrefl b) (max_lt ha hk)

/-- If every summand belongs to the open ball, so does the sum. Even a
nondiscrete ultrametric field has closed open balls. -/
theorem norm_sum_lt {t : ℝ} {ι : Type*} {f : ι → K} {r : K} (ht : 0 < t)
    (hf : HasSum f r) (h : ∀ i, ‖f i‖ < t) : ‖r‖ < t := by
  have hx : r ∈ Metric.ball (0 : K) t := by
    apply (IsUltrametricDist.isClosed_ball 0 t).mem_of_tendsto hf
    apply Filter.Eventually.of_forall
    intro s
    simp only [Metric.mem_ball, dist_zero_right]
    classical
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (norm_add_le_max _ _).trans_lt (max_lt (h a) ih)
  simpa [Metric.mem_ball] using hx

/-- The remainder of a principal coefficient with minimum weight `d`.
Coefficients include slow factors. They are integral and are small at
bidegrees specified by `small`. The two degrees count factors from
`α,κ` and from `γ`, respectively. Minimum weight excludes `γ`. -/
def Remainder (α κ γ : K) (d : ℕ) (small : ℕ → ℕ → Prop) (r : K) : Prop :=
  ∃ (ι : Type) (f : ι → K), HasSum f r ∧
    ∀ s, ∃ (i j l : ℕ) (c : K),
      f s = c * (α ^ i * κ ^ j * γ ^ l) ∧ ‖c‖ ≤ 1 ∧ d ≤ i + j + l ∧
      (i + j + l = d → l = 0) ∧ (small (i + j) l → ‖c‖ < 1)

/-- Reduce an estimate on the entire series to a real monomial inequality. -/
theorem Remainder.norm_lt {α κ γ r : K} {d : ℕ} {small : ℕ → ℕ → Prop}
    (h : Remainder α κ γ d small r) {t : ℝ} (ht : 0 < t)
    (hbound : ∀ (n l : ℕ) (c : ℝ), c ≤ 1 → d ≤ n + l → (n + l = d → l = 0) →
      (small n l → c < 1) → c * ((max ‖α‖ ‖κ‖) ^ n * ‖γ‖ ^ l) < t) : ‖r‖ < t := by
  obtain ⟨ι, f, hf, hterms⟩ := h
  apply norm_sum_lt ht hf
  intro s
  obtain ⟨i, j, l, c, he, hc, hw, hm, hs⟩ := hterms s
  rw [he, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  refine lt_of_le_of_lt ?_ (hbound (i + j) l ‖c‖ hc hw hm hs)
  rw [pow_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
    (pow_nonneg (norm_nonneg _) _)
    (pow_nonneg ((norm_nonneg _).trans (le_max_left _ _)) _)

/-- In the first two poles, every omitted term at minimum weight has
at least one extra small factor. -/
def LowError (α κ γ : K) (d : ℕ) (r : K) : Prop :=
  Remainder α κ γ d (fun n l => n + l = d) r

/-- At the eighth pole, the pure `γ^10` coefficient has been removed. -/
def EighthError (α κ γ : K) (r : K) : Prop :=
  Remainder α κ γ 9 (fun n l => n = 0 ∧ l = 10) r

theorem LowError.norm_lt {α κ γ r : K} {d : ℕ} (h : LowError α κ γ d r)
    (hb : 0 < max ‖α‖ ‖κ‖) (hB : max (max ‖α‖ ‖κ‖) ‖γ‖ < 1)
    (hgap : max (max ‖α‖ ‖κ‖) ‖γ‖ ^ (d + 1) < (max ‖α‖ ‖κ‖) ^ d) :
    ‖r‖ < (max ‖α‖ ‖κ‖) ^ d := by
  let b := max ‖α‖ ‖κ‖
  let B := max b ‖γ‖
  have hB₀ : 0 ≤ B := hb.le.trans (le_max_left _ _)
  apply Remainder.norm_lt h (pow_pos hb d)
  intro n l c hc hw hm hs
  rcases hw.eq_or_lt with he | he
  · have hl := hm he.symm
    have hn : n = d := by simpa [hl] using he.symm
    have hc' := hs he.symm
    rw [hl, hn, pow_zero, mul_one]
    exact mul_lt_of_lt_one_left (pow_pos hb d) hc'
  · calc
      c * (b ^ n * ‖γ‖ ^ l) ≤ b ^ n * ‖γ‖ ^ l :=
        mul_le_of_le_one_left (mul_nonneg (pow_nonneg hb.le _) (pow_nonneg (norm_nonneg _) _)) hc
      _ ≤ B ^ (n + l) := by
        rw [pow_add]
        exact mul_le_mul (pow_le_pow_left₀ hb.le (le_max_left _ _) _)
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
          (pow_nonneg (norm_nonneg _) _) (pow_nonneg hB₀ _)
      _ ≤ B ^ (d + 1) := pow_le_pow_of_le_one hB₀ hB.le he
      _ < b ^ d := hgap

/-- The first two equations force `m₀ ≥ 4g/3`. -/
theorem four_thirds {α κ γ : K} (h₃ : ‖(3 : K)‖ < 1)
    (ha : ‖α‖ < 1) (hk : ‖κ‖ < 1) (hg : ‖γ‖ < 1)
    (h₁ : LowError α κ γ 2 (-quadratic α κ))
    (h₂ : LowError α κ γ 3 (-cubic α κ)) : (max ‖α‖ ‖κ‖) ^ 3 ≤ ‖γ‖ ^ 4 := by
  let b := max ‖α‖ ‖κ‖
  let B := max b ‖γ‖
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (le_max_left _ _)
  have hb₁ : b < 1 := max_lt ha hk
  have hB : B < 1 := max_lt hb₁ hg
  apply le_of_not_gt
  intro h
  have hb : 0 < b := by
    apply lt_of_pow_lt_pow_left₀ 3 hb₀
    rw [zero_pow (by decide : 3 ≠ 0)]
    exact (pow_nonneg (norm_nonneg _) _).trans_lt h
  have h4 : B ^ 4 < b ^ 3 := by
    rcases max_choice b ‖γ‖ with he | he
    · exact (congrArg (· ^ 4) he).trans_lt (pow_lt_pow_right_of_lt_one₀ hb hb₁ (by decide))
    · exact (congrArg (· ^ 4) he).trans_lt h
  have h3 : B ^ 3 < b ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hb₀
    calc
      b * B ^ 3 ≤ B * B ^ 3 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hb₀.trans (le_max_left _ _)) _)
      _ = B ^ 4 := (pow_succ' B 3).symm
      _ < b ^ 3 := h4
      _ = b * b ^ 2 := pow_succ' b 2
  exact initial_forms h₃ (by simpa only [norm_neg] using h₁.norm_lt hb hB h3)
    (by simpa only [norm_neg] using h₂.norm_lt hb hB h4)

/-- At weight nine we gain two powers of `‖γ‖`. At any higher weight,
one factor of `α` or `κ` already gives a strict gain over `γ`. -/
theorem EighthError.norm_lt {α κ γ r : K} (h : EighthError α κ γ r)
    (hg₀ : 0 < ‖γ‖) (hg : ‖γ‖ < 1) (h43 : (max ‖α‖ ‖κ‖) ^ 3 ≤ ‖γ‖ ^ 4) :
    ‖r‖ < ‖γ‖ ^ 10 := by
  let b := max ‖α‖ ‖κ‖
  have hb : 0 ≤ b := (norm_nonneg _).trans (le_max_left _ _)
  have hbg : b < ‖γ‖ :=
    lt_of_pow_lt_pow_left₀ 3 hg₀.le
      (h43.trans_lt (pow_lt_pow_right_of_lt_one₀ hg₀ hg (by decide)))
  have h9 : b ^ 9 < ‖γ‖ ^ 10 := by
    calc
      b ^ 9 = (b ^ 3) ^ 3 := pow_mul b 3 3
      _ ≤ (‖γ‖ ^ 4) ^ 3 := pow_le_pow_left₀ (pow_nonneg hb _) h43 _
      _ = ‖γ‖ ^ 12 := (pow_mul ‖γ‖ 4 3).symm
      _ < ‖γ‖ ^ 10 := pow_lt_pow_right_of_lt_one₀ hg₀ hg (by decide)
  apply Remainder.norm_lt h (pow_pos hg₀ 10)
  intro n l c hc hw hm hs
  have hint : c * (b ^ n * ‖γ‖ ^ l) ≤ b ^ n * ‖γ‖ ^ l :=
    mul_le_of_le_one_left (mul_nonneg (pow_nonneg hb _) (pow_nonneg hg₀.le _)) hc
  rcases hw.eq_or_lt with he | he
  · apply hint.trans_lt
    have hl := hm he.symm
    have hn : n = 9 := by simpa [hl] using he.symm
    rwa [hl, hn, pow_zero, mul_one]
  · rcases eq_or_ne n 0 with hn | hn
    · subst n
      rw [zero_add] at he
      rcases (show 10 ≤ l from he).eq_or_lt with hl | hl
      · subst l
        rw [pow_zero, one_mul]
        exact mul_lt_of_lt_one_left (pow_pos hg₀ _) (hs ⟨rfl, rfl⟩)
      · apply hint.trans_lt
        rw [pow_zero, one_mul]
        exact pow_lt_pow_right_of_lt_one₀ hg₀ hg hl
    · calc
        c * (b ^ n * ‖γ‖ ^ l) ≤ b ^ n * ‖γ‖ ^ l := hint
        _ < ‖γ‖ ^ n * ‖γ‖ ^ l :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hbg hb hn) (pow_pos hg₀ l)
        _ = ‖γ‖ ^ (n + l) := (pow_add _ _ _).symm
        _ ≤ ‖γ‖ ^ 10 := pow_le_pow_of_le_one hg₀.le hg.le he

/-- The eighth equation rules out nonzero `γ` after the slope comparison. -/
theorem gamma_eq_zero {α κ γ : K} (h₃ : ‖(3 : K)‖ < 1) (hg : ‖γ‖ < 1)
    (h43 : (max ‖α‖ ‖κ‖) ^ 3 ≤ ‖γ‖ ^ 4)
    (h₈ : EighthError α κ γ (-(980 * γ ^ 10))) : γ = 0 := by
  by_contra hne
  have h := h₈.norm_lt (norm_pos_iff.mpr hne) hg h43
  rw [norm_neg, norm_mul, norm_980 h₃, one_mul, norm_pow] at h
  exact (lt_irrefl _) h

/-- The three leading equations force the active parameters to vanish. -/
theorem vanish {α κ γ : K} (h₃ : ‖(3 : K)‖ < 1)
    (ha : ‖α‖ < 1) (hk : ‖κ‖ < 1) (hg : ‖γ‖ < 1)
    (h₁ : LowError α κ γ 2 (-quadratic α κ))
    (h₂ : LowError α κ γ 3 (-cubic α κ))
    (h₈ : EighthError α κ γ (-(980 * γ ^ 10))) : α = 0 ∧ γ = 0 ∧ κ = 0 := by
  have h43 := four_thirds h₃ ha hk hg h₁ h₂
  have hz := gamma_eq_zero h₃ hg h43 h₈
  rw [hz, norm_zero, zero_pow (by decide : 4 ≠ 0)] at h43
  have hb : max ‖α‖ ‖κ‖ ≤ 0 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) le_rfl
    rwa [zero_pow (by decide : 3 ≠ 0)]
  obtain ⟨ha', hk'⟩ := max_le_iff.mp hb
  exact ⟨norm_eq_zero.mp (ha'.antisymm (norm_nonneg _)), hz,
    norm_eq_zero.mp (hk'.antisymm (norm_nonneg _))⟩

/-- In the block coordinates `κ = -ξη`, the active block vanishes and
at least one of the two off-diagonal blocks vanishes. -/
theorem leading_vanish {α κ γ ξ η : K} (h₃ : ‖(3 : K)‖ < 1)
    (ha : ‖α‖ < 1) (hg : ‖γ‖ < 1) (hx : ‖ξ‖ < 1) (hy : ‖η‖ < 1)
    (hκ : κ = -(ξ * η))
    (h₁ : LowError α κ γ 2 (-quadratic α κ))
    (h₂ : LowError α κ γ 3 (-cubic α κ))
    (h₈ : EighthError α κ γ (-(980 * γ ^ 10))) : α = 0 ∧ γ = 0 ∧ ξ * η = 0 := by
  have hk : ‖κ‖ < 1 := by
    rw [hκ, norm_neg, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy.le).trans_lt hx
  obtain ⟨hα, hγ, hκ'⟩ := vanish h₃ ha hk hg h₁ h₂ h₈
  exact ⟨hα, hγ, neg_eq_zero.mp (hκ.symm.trans hκ')⟩

end Turns.Leading
