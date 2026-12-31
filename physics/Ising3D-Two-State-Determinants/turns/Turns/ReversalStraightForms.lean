import Turns.Leading
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Positivity

/-!
# Four resonant principal coefficients on the straight boundary

The two marked axes have the same visit number. Their pole orders are
`2j-1` each, so the binomial numerator supplies `4j-2n` powers of τ.
All divisions are exact before reduction. The strict estimates in the
valued field need no extension to choose a square root of the scale.
-/
namespace Turns.Reversal.Straight
open IsUltrametricDist

section Forms
variable {R : Type*} [CommRing R]

/-- Leading coefficient of the one-axis moment at the pole. -/
def lead (j : ℕ) := Nat.choose (2*(j-1)) (j-1)

theorem dvd_lead (j : ℕ) (hj : 0 < j) : j ∣ lead j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact Nat.succ_dvd_centralBinom k

/-- Zero, one and two active partners give a value and its first and
second differences. -/
def partner (n : ℕ) (D e : R) :=
  D ^ n + 4 * ((D-e) ^ n - D ^ n) +
    4 * ((D-2*e) ^ n - 2 * (D-e) ^ n + D ^ n)

def oneForm (n : ℕ) (D e : R) : R :=
  (-1 : R) ^ (n+1) * ((lead n / n : ℕ) : R) * partner n D e

theorem oneForm_clear (n : ℕ) (hn : 0 < n) (D e : R) :
    n * oneForm n D e = (-1 : R) ^ (n+1) * (lead n : R) * partner n D e := by
  rw [oneForm, ← mul_assoc, mul_left_comm (n : R), ← Nat.cast_mul,
    Nat.mul_div_cancel' (dvd_lead n hn)]

def pairCoeff (n j : ℕ) : ℕ :=
  lead j ^ 2 / j * (2*j).choose (4*j-2*n)

theorem pairCoeff_clear (n j : ℕ) (hj : 0 < j) :
    j * pairCoeff n j = lead j ^ 2 * (2*j).choose (4*j-2*n) := by
  rw [pairCoeff, ← mul_assoc, Nat.mul_div_cancel' (dvd_pow (dvd_lead j hj) (by decide : 2 ≠ 0))]

def twoForm (n : ℕ) (V B : R) : R :=
  -(∑ j ∈ Finset.range (n+1), if n ≤ 2*j then
      (pairCoeff n j : R) * V ^ (2*n-2*j) * B ^ (4*j-2*n) else 0)

theorem one_first (D e : R) : oneForm 1 D e = D - 4*e := by
  rw [oneForm, show lead 1 / 1 = 1 by decide, Nat.cast_one, partner]
  ring

theorem one_fourth (D e : R) : oneForm 4 D e =
    -5 * (D ^ 4 - 4 * (D-e) ^ 4 + 4 * (D-2*e) ^ 4) := by
  rw [oneForm, show lead 4 / 4 = 5 by decide, Nat.cast_ofNat, partner]
  ring

theorem one_resonance (e : R) : oneForm 4 e e = -25 * e ^ 4 := by
  rw [one_fourth]; ring

theorem two_second (V B : R) : twoForm 2 V B = -(V ^ 2 + 2 * B ^ 4) := by
  norm_num [twoForm, Finset.sum_range_succ, pairCoeff, lead, Nat.choose]

theorem two_sixth (V B : R) : twoForm 6 V B =
    -(12 * V ^ 6 + 7000 * V ^ 4 * B ^ 4 + 44100 * V ^ 2 * B ^ 8 + 10584 * B ^ 12) := by
  have hj : pairCoeff 6 3 = 12 ∧ pairCoeff 6 4 = 7000 ∧
      pairCoeff 6 5 = 44100 ∧ pairCoeff 6 6 = 10584 := by decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hj
  norm_num [twoForm, Finset.sum_range_succ, h₁,h₂,h₃,h₄]

end Forms

section Norms
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem add_lt {x y : K} {t : ℝ} (hx : ‖x‖ < t) (hy : ‖y‖ < t) :
    ‖x + y‖ < t := (norm_add_le_max _ _).trans_lt (max_lt hx hy)

theorem sub_lt {x y : K} {t : ℝ} (hx : ‖x‖ < t) (hy : ‖y‖ < t) :
    ‖x - y‖ < t := by rw [sub_eq_add_neg]; exact add_lt hx (by rwa [norm_neg])

theorem norm_sub_max (x y : K) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa using norm_add_le_max x (-y)

theorem norm_mod_zero (h₃ : ‖(3 : K)‖ < 1) (k : ℕ) : ‖(3 : K) * k‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K k)).trans_lt h₃

theorem norm_mod_one (h₃ : ‖(3 : K)‖ < 1) (k : ℕ) : ‖(3 : K) * k + 1‖ = 1 := by
  have h' : ‖(3 : K) * k‖ < ‖(1 : K)‖ := by simpa using norm_mod_zero h₃ k
  rw [norm_add_eq_max_of_norm_ne_norm h'.ne, max_eq_right h'.le, norm_one]

private theorem norm_diff_pow {x y : K} {t : ℝ} (ht : 0 < t)
    (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) (h : ‖x-y‖ < t) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by ring, pow_succ]
    apply add_lt
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right ih ht)
    · rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy n)
        (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h (pow_pos ht _))

/-- First and seventh poles improve both shifts strictly. The variable `u`
is the square of the norm scale. -/
theorem one_strict {u : ℝ} {D e : K} (h₃ : ‖(3 : K)‖ < 1)
    (hD : ‖D‖ ≤ u) (he : ‖e‖ ≤ u) (h₁ : ‖oneForm 1 D e‖ < u)
    (h₇ : ‖oneForm 4 D e‖ < u ^ 4) : ‖D‖ < u ∧ ‖e‖ < u := by
  have hu := (norm_nonneg _).trans_lt h₁
  rw [one_first] at h₁
  have hde : ‖D-e‖ < u := by
    rw [show D-e = D-4*e + 3*e by ring]
    apply add_lt h₁
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hu h₃)
  have h₄ : ‖(4 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 4
  have h₅ : ‖(5 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 5
  have h₂₅ : ‖(25 : K)‖ = 1 := by convert norm_mod_one h₃ 8 using 2; norm_num
  have hsmall {x : K} (hx : ‖x‖ < u ^ 4) {a : K} (ha : ‖a‖ ≤ 1) :
      ‖a*x‖ < u ^ 4 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hx
  have hdiff : ‖oneForm 4 D e - oneForm 4 e e‖ < u ^ 4 := by
    rw [one_fourth, one_fourth]
    rw [show -5 * (D ^ 4 - 4 * (D-e) ^ 4 + 4 * (D-2*e) ^ 4) -
        -5 * (e ^ 4 - 4 * (e-e) ^ 4 + 4 * (e-2*e) ^ 4) =
        -5 * ((D^4-e^4) - 4*(D-e)^4 + 4*((D-2*e)^4-(-e)^4)) by ring]
    apply hsmall _ (by rwa [norm_neg])
    apply add_lt
    · apply sub_lt (norm_diff_pow hu hD he hde 4)
      exact hsmall (by rw [norm_pow]; exact pow_lt_pow_left₀ hde (norm_nonneg _) (by decide)) h₄
    · apply hsmall _ h₄
      apply norm_diff_pow hu _ (by rwa [norm_neg]) (by rwa [show D-2*e - -e = D-e by ring])
      refine (norm_sub_max _ _).trans (max_le hD ?_)
      rw [norm_mul, Leading.norm_two h₃, one_mul]
      exact he
  have hs := sub_lt h₇ hdiff
  rw [sub_sub_cancel, one_resonance, norm_mul, norm_neg, h₂₅, one_mul, norm_pow] at hs
  have he' := lt_of_pow_lt_pow_left₀ 4 hu.le hs
  have hs' := add_lt hde he'
  rw [sub_add_cancel] at hs'
  exact ⟨hs', he'⟩

/-- The second pole forces the two sizes to balance if either saturates.
The tenth pole then has a unique leading term, of coefficient 7000. -/
theorem two_strict {u : ℝ} {V B : K} (h₃ : ‖(3 : K)‖ < 1) (hu : 0 < u)
    (hV : ‖V‖ ≤ u) (hB : ‖B‖ ^ 2 ≤ u)
    (h₂ : ‖twoForm 2 V B‖ < u ^ 2) (h₁₀ : ‖twoForm 6 V B‖ < u ^ 6) :
    ‖V‖ < u ∧ ‖B‖ ^ 2 < u := by
  rw [two_second, norm_neg] at h₂
  have hvb : ‖V‖ < u ↔ ‖B‖ ^ 2 < u := by
    constructor
    · intro h
      have h' := sub_lt h₂ (show ‖V ^ 2‖ < u ^ 2 by
        rw [norm_pow]; exact pow_lt_pow_left₀ h (norm_nonneg _) (by decide))
      rw [add_sub_cancel_left, norm_mul, Leading.norm_two h₃, one_mul, norm_pow,
        show (4:ℕ) = 2*2 from rfl, pow_mul] at h'
      exact lt_of_pow_lt_pow_left₀ 2 hu.le h'
    · intro h
      have h' := sub_lt h₂ (show ‖2 * B ^ 4‖ < u ^ 2 by
        rw [norm_mul, Leading.norm_two h₃, one_mul, norm_pow,
          show (4:ℕ) = 2*2 from rfl, pow_mul]
        exact pow_lt_pow_left₀ h (sq_nonneg _) (by decide))
      rw [add_sub_cancel_right, norm_pow] at h'
      exact lt_of_pow_lt_pow_left₀ 2 hu.le h'
  rcases hV.eq_or_lt with h | h
  · have hb : ‖B‖ ^ 2 = u := hB.eq_or_lt.resolve_right (mt hvb.mpr h.not_lt)
    have h₁₂ : ‖(12 : K)‖ < 1 := by convert norm_mod_zero h₃ 4 using 2; norm_num
    have h₇ : ‖(7000 : K)‖ = 1 := by convert norm_mod_one h₃ 2333 using 2; norm_num
    have h₄ : ‖(44100 : K)‖ < 1 := by convert norm_mod_zero h₃ 14700 using 2; norm_num
    have h₅ : ‖(10584 : K)‖ < 1 := by convert norm_mod_zero h₃ 3528 using 2; norm_num
    have hpow (n : ℕ) : ‖B ^ (2*n)‖ = u ^ n := by rw [norm_pow, pow_mul, hb]
    have hsmall : ‖12 * V ^ 6 + 44100 * V ^ 2 * B ^ 8 + 10584 * B ^ 12‖ < u ^ 6 := by
      apply add_lt
      · apply add_lt
        · rw [norm_mul, norm_pow, h]
          exact mul_lt_of_lt_one_left (pow_pos hu _) h₁₂
        · rw [norm_mul, norm_mul, hpow 4, norm_pow, h, mul_assoc, ← pow_add]
          exact mul_lt_of_lt_one_left (pow_pos hu _) h₄
      · rw [norm_mul, hpow 6]
        exact mul_lt_of_lt_one_left (pow_pos hu _) h₅
    rw [two_sixth, norm_neg] at h₁₀
    have hc := sub_lt h₁₀ hsmall
    rw [show (12 * V ^ 6 + 7000 * V ^ 4 * B ^ 4 + 44100 * V ^ 2 * B ^ 8 + 10584 * B ^ 12) -
        (12 * V ^ 6 + 44100 * V ^ 2 * B ^ 8 + 10584 * B ^ 12) = 7000 * V ^ 4 * B ^ 4 by ring,
      norm_mul, norm_mul, h₇, one_mul, hpow 2, norm_pow, h, ← pow_add] at hc
    exact absurd hc (lt_irrefl _)
  · exact ⟨h,hvb.mp h⟩

end Norms
end Turns.Reversal.Straight
