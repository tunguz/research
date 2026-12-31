import Turns.ReversalSharedUbHigh
import Turns.PressureEuler
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Closing both ranges of the pressure scale in the unit-b chart

When ‖y‖ > 1, the order-36 sixth difference has a dominant pressure
coefficient by the Euler congruences. It controls the two preceding
differences. Thus this chart can be excluded without using the integrality
of all the walk moments at the second scale.
-/

namespace Turns.Reversal.Ub

open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {P : ℕ → K} {D y t r j : K} {T : ℝ}

private theorem W36 (h₃ : ‖(3 : K)‖ < 1) (hd : ‖D‖ < ‖y‖) :
    ‖W D y 10‖ = ‖y‖^6 := by
  let z (j : ℕ) := Pressure.z (2*(10+j)+4)
  have hz : ‖(z 6 : K) * D^0 * y^6‖ = ‖y‖^6 := by
    rw [pow_zero, mul_one, norm_mul, norm_pow, norm_unit h₃, one_mul]
    exact Pressure.z_unit 2
  refine (of_sub_lt ?_).trans hz
  rw [hz]
  change ‖poly D y z - _‖ < _
  rw [poly, add_sub_cancel_right]
  repeat' first | apply add_lt | exact monomial_lt_right _ (by decide) (by decide) hd

theorem large_scale (h₃ : ‖(3 : K)‖ < 1) (hd : ‖D‖ < 1) (hy : 1 < ‖y‖)
    (hP : Matches P y) (h36 : ‖six D P 10‖ < T^12) (k : ℕ) (hk : k ≤ 10) :
    ‖six D P k‖ < T^12 := by
  have he := hd.trans hy
  rw [hP.difference,norm_mul,norm_mul,norm_pow]
  rw [hP.difference,norm_mul,norm_mul,norm_pow,W36 h₃ he] at h36
  have hn := norm_W D y k
  rw [max_eq_right he.le] at hn
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy.le hk)
    (norm_nonneg _)) hn (norm_nonneg _) (by positivity)).trans_lt h36

/-- After proving the strict bounds on r and j, only the low rows remain. -/
structure Low (P : ℕ → K) (D t r j : K) (T : ℝ) : Prop where
  four : ‖P 0 - t^4‖ < T^4
  six : ‖P 1 - 2*t^6‖ < T^6
  eight : ‖P 2 - (-16*D^3*r^2)‖ < T^8
  ten : ‖P 3 - (-20*D^4*r^2 + 120*t^2*D^2*j - 240*t^2*D*r^2)‖ < T^9

private theorem norm_6 (h₃ : ‖(3 : K)‖ < 1) :
    ‖(Pressure.z 6 : K)‖ = 1 := by
  apply norm_unit h₃
  rw [Pressure.z_table_le_twenty _ (by decide)]
  decide

private theorem norm_8 (h₃ : ‖(3 : K)‖ < 1) :
    ‖(Pressure.z 8 : K)‖ = 1 := by
  apply norm_unit h₃
  rw [Pressure.z_table_le_twenty _ (by decide)]
  decide

private theorem leading_norm {u v : K} {b : ℝ} (he : ‖u - v‖ < b) (hu : ‖u‖ = b) :
    ‖v‖ = b := by
  rw [← hu, norm_sub_rev] at he
  exact (of_sub_lt he).trans hu

private theorem last_bound (ht : 0 < T) (he : ‖t‖ = T)
    (hr : ‖r‖ < T^3) (hj : ‖j‖ < T^6) (hD : T < ‖D‖) (hd : ‖D‖ < 1)
    (h : Low P D t r j T) : ‖P 3 - (-20*D^4*r^2)‖ < T^8 * ‖D‖ := by
  have hpos := ht.trans hD
  have h1 : ‖120*t^2*D^2*j‖ < T^8 * ‖D‖ := by
    simp only [norm_mul, norm_pow, he]
    have h120 : ‖(120 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 120
    calc
      _ ≤ 1*T^2*‖D‖^2*‖j‖ := by gcongr
      _ ≤ 1*T^2*‖D‖*‖j‖ := by
        have : ‖D‖^2 ≤ ‖D‖ := by simpa using pow_le_pow_of_le_one hpos.le hd.le (show 1 ≤ 2 by decide)
        gcongr
      _ < 1*T^2*‖D‖*T^6 := mul_lt_mul_of_pos_left hj (by positivity)
      _ = _ := by ring
  have h2 : ‖240*t^2*D*r^2‖ < T^8 * ‖D‖ := by
    simp only [norm_mul, norm_pow, he]
    have h240 : ‖(240 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 240
    calc
      _ ≤ 1*T^2*‖D‖*‖r‖^2 := by gcongr
      _ < 1*T^2*‖D‖*(T^3)^2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr (norm_nonneg _) (by decide)) (by positivity)
      _ = _ := by ring
  have h3 := h.ten.trans (show T^9 < T^8 * ‖D‖ by
    rw [show T^9 = T^8 * T by ring]
    exact mul_lt_mul_of_pos_left hD (by positivity))
  have ha := add_lt h3 (sub_lt h1 h2)
  convert ha using 2
  ring

theorem no_low (h₃ : ‖(3 : K)‖ < 1) (ht : 0 < T) (ht' : T < 1) (he : ‖t‖ = T)
    (hr : ‖r‖ < T^3) (hj : ‖j‖ < T^6) (hd : ‖D‖ < 1)
    (hP : Matches P y) (h : Low P D t r j T) : False := by
  have h4 := h.four
  have h6 := h.six
  rw [← he, ← norm_pow] at h4
  have hp := of_sub_lt h4
  rw [norm_pow, he] at hp
  have h6n : ‖2*t^6‖ = T^6 := by rw [norm_mul, Leading.norm_two h₃, one_mul, norm_pow, he]
  rw [← h6n] at h6
  have hf := (of_sub_lt h6).trans h6n
  rw [hP 1, norm_mul, norm_mul, hp, pow_one, norm_6 h₃, mul_one] at hf
  have hy : ‖y‖ = T^2 := mul_left_cancel₀ (pow_pos ht 4).ne' (hf.trans (by ring))
  have h8 : ‖P 2‖ = T^8 := by
    rw [hP 2, norm_mul, norm_mul, hp, norm_pow, hy, norm_8 h₃, mul_one]
    ring
  have hs := leading_norm h.eight h8
  have hu : ‖(16 : K)‖ = 1 := by simpa using norm_unit h₃ (by decide : ¬ (3 : ℤ) ∣ 16)
  rw [norm_mul, norm_mul, norm_neg, hu, one_mul, norm_pow,norm_pow] at hs
  have hD : T < ‖D‖ := by
    by_contra! he'
    have hx : ‖D‖^3 * ‖r‖^2 ≤ T^3 * (T^3)^2 := by gcongr
    rw [hs, show T^3 * (T^3)^2 = T^8 * T by ring] at hx
    exact (mul_lt_of_lt_one_right (pow_pos ht 8) ht').not_ge hx
  have h10n : ‖-20*D^4*r^2‖ = T^8 * ‖D‖ := by
    have hu' : ‖(20 : K)‖ = 1 := by simpa using norm_unit h₃ (by decide : ¬ (3 : ℤ) ∣ 20)
    rw [norm_mul, norm_mul, norm_neg, hu', one_mul, norm_pow,norm_pow,← hs]
    ring
  have h10 := last_bound ht he hr hj hD hd h
  rw [← h10n] at h10
  have hm := (of_sub_lt h10).trans h10n
  rw [hP 3,norm_mul,norm_mul,hp,norm_pow,hy] at hm
  have hn := mul_le_of_le_one_right (show 0 ≤ T^4 * (T^2)^3 by positivity)
      (norm_intCast_le_one K (Pressure.z (2*3+4)))
  rw [hm,show T^4 * (T^2)^3 = T^8 * T^2 by ring] at hn
  exact (mul_lt_mul_of_pos_left ((show T^2 < T by
    rw [sq]; exact mul_lt_of_lt_one_right ht ht').trans hD) (pow_pos ht 8)).not_ge hn

/-- The high forms are independent of the total pressure scale. -/
structure High (P : ℕ → K) (D r j : K) (T : ℝ) : Prop extends Corrected P D T where
  four : ‖P 0‖ ≤ T^4
  thirtytwo : ‖six D P 8 - (r^4 + 2*j^2)‖ < T^12
  thirtyfour : ‖six D P 9 - 2*r^2*j‖ < T^12
  thirtysix : ‖six D P 10‖ < T^12

theorem high_strict (h₃ : ‖(3 : K)‖ < 1) (ht : 0 < T) (ht' : T < 1)
    (hy : 0 < ‖y‖) (hd : ‖D‖ < 1) (hP : Matches P y) (h : High P D r j T) :
    ‖r‖ < T^3 ∧ ‖j‖ < T^6 := by
  have hs (k : ℕ) (hl : 8 ≤ k) (hu : k ≤ 10) : ‖six D P k‖ < T^12 := by
    rcases le_or_gt ‖y‖ 1 with h'|h'
    · exact high_small h₃ hd hy h' ht ht' hP h.four h.toCorrected k hl
    · exact large_scale h₃ hd h' hP h.thirtysix k hu
  apply both_small h₃ ht
  · simpa only [sub_sub_cancel] using sub_lt (hs 8 (by decide) (by decide)) h.thirtytwo
  · simpa only [sub_sub_cancel] using sub_lt (hs 9 (by decide) (by decide)) h.thirtyfour

omit [IsUltrametricDist K] in
theorem choose_scale (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) (hr : ‖r‖ < 1) (hj : ‖j‖ < 1) :
    ∃ T : ℝ, 0 < T ∧ T < 1 ∧ ‖t‖ ≤ T ∧ ‖r‖ ≤ T^3 ∧ ‖j‖ ≤ T^6 ∧
      (‖r‖ < T^3 → ‖j‖ < T^6 → ‖t‖ = T) := by
  let M := max (‖t‖^6) (max (‖r‖^2) ‖j‖)
  have ht6 : ‖t‖^6 ≤ M := le_max_left _ _
  have hr2 : ‖r‖^2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hj1 : ‖j‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hp := (pow_pos ht 6).trans_le ht6
  have hl : M < 1 := max_lt (pow_lt_one₀ ht.le ht' (by decide))
    (max_lt (pow_lt_one₀ (norm_nonneg _) hr (by decide)) hj)
  let T := M ^ (6 : ℝ)⁻¹
  have he : T^6 = M := Real.rpow_inv_natCast_pow hp.le (by decide : (6 : ℕ) ≠ 0)
  have hs := Real.rpow_pos_of_pos hp ((6 : ℝ)⁻¹)
  refine ⟨T, hs, lt_of_pow_lt_pow_left₀ 6 zero_le_one (by rw [he, one_pow]; exact hl),
    le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) hs.le (ht6.trans_eq he.symm),
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (hr2.trans_eq ?_),
    hj1.trans_eq he.symm, ?_⟩
  · rw [← he]
    ring
  · intro hr' hj'
    have hlt : max (‖r‖^2) ‖j‖ < M := by
      rw [← he]
      apply max_lt _ hj'
      exact (pow_lt_pow_left₀ hr' (norm_nonneg _) (show 2 ≠ 0 by decide)).trans_eq (by ring)
    have ht' : ‖t‖^6 = T^6 := by
      rw [he]
      rcases le_total (max (‖r‖^2) ‖j‖) (‖t‖^6) with ha|ha
      · exact (max_eq_left ha).symm
      · exact False.elim (hlt.not_ge (max_eq_right ha).le)
    exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) hs.le ht'.le)
      (le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) ht.le ht'.ge)

end Turns.Reversal.Ub
