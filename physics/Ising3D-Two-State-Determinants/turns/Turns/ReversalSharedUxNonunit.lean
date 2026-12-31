import Turns.ReversalSharedUxScaled

/-!
# The nonunit-E chart from the first six shifted rows

In the first normalization rows 14 and 16 already give the forms previously
read at 20 and 22. A second normalization and three integer combinations
of rows 8 through 16 remove all lower terms. The retained coefficient 6720
has valuation exactly that of 3. This single nonunit is essential to the
strict estimate used in the last comparison.
-/
namespace Turns.Reversal.Shared.Ux
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {x : X K} {s : ℝ}

set_option maxHeartbeats 1500000

private lemma compare_t (hp : 0 < s) (hs : s < 1) (h₃ : ‖(3:K)‖ < 1)
    (h : ShortScaled x) (hw : Good s x wbound) :
    ‖56*x.t^6 + 76*(x.e*x.i)^2‖ < s^12 := by
  have a := zero_diff h.tenth (bound10 hp hs h₃ hw)
  have b := zero_diff h.fourteenth (bound14 hp hs h₃ hw)
  have c := zero_diff h.sixteenth (bound16 hp hs h₃ hw)
  have e := add_lt (sub_lt (natmul_lt 56 a) (natmul_lt 120 b)) (natmul_lt 70 c)
  push_cast at e
  convert e using 2
  ring

private lemma compare_y (hp : 0 < s) (hs : s < 1) (h₃ : ‖(3:K)‖ < 1)
    (h : ShortScaled x) (hw : Good s x wbound) :
    ‖336*x.t^4 - 7000*x.y^2 + 38*(x.e*x.i)^2‖ < s^12 := by
  have a := zero_diff h.eighth (bound8 hp hs h₃ hw)
  have b := zero_diff h.fourteenth (bound14 hp hs h₃ hw)
  have c := zero_diff h.sixteenth (bound16 hp hs h₃ hw)
  have e := add_lt (sub_lt (natmul_lt 14 a) (natmul_lt 32 b)) (natmul_lt 21 c)
  push_cast at e
  convert e using 2
  ring

private lemma compare_three (hp : 0 < s) (hs : s < 1) (h₃ : ‖(3:K)‖ < 1)
    (h : ShortScaled x) (hw : Good s x wbound) :
    ‖6720*(x.e*x.i)^2‖ < s^16 := by
  have a := zero_diff h.twelfth (strict12 hp hs h₃ hw)
  have b := zero_diff h.fourteenth (strict14 hp hs h₃ hw)
  have c := zero_diff h.sixteenth (strict16 hp hs h₃ hw)
  have e := add_lt (sub_lt (natmul_lt 28 a) (natmul_lt 48 b)) (natmul_lt 21 c)
  push_cast at e
  have h27 : ‖(27:K)‖ < 1 := by
    rw [show (27:K) = 3^3 by norm_num, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h₃ (by decide)
  have resid : ‖27 * (x.e^3 * x.t^2 * x.i)‖ < s^16 := by
    have bound : ‖x.e^3 * x.t^2 * x.i‖ ≤ s^16 :=
      (((hw.e.pow 3).mul hp (hw.t.pow 2)).mul hp hw.i).le
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (pow_pos hp _) h27)
  convert add_lt e resid using 2
  ring

private lemma peak (hp : 0 < s) (hs : s < 1) (h₃ : ‖(3:K)‖ < 1)
    (h : ShortScaled x) (hw : Good s x wbound)
    (peak : ‖x.t‖ = s^2 ∨ ‖x.e*x.i‖ = s^6) : ‖x.e*x.i‖ = s^6 := by
  rcases peak with ht|hei
  · have u₁ : ‖(56:K)‖ = 1 := by
      have h' := unit_three h₃ (-19)
      norm_num at h'
      exact h'
    have u₂ : ‖(76:K)‖ = 1 := by convert unit_three h₃ 25 using 2; norm_num
    have hθ : ‖56*x.t^6‖ = s^12 := by
      rw [norm_mul, u₁, one_mul, norm_pow, ht, ← pow_mul]
    have he := same_norm (y := -(76*(x.e*x.i)^2)) hθ
      (by rw [sub_neg_eq_add]; exact compare_t hp hs h₃ h hw)
    rw [norm_neg, norm_mul, u₂, one_mul, norm_pow,
      show 12 = 6 * 2 by rfl, pow_mul] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg hp.le _)).mp he
  · exact hei

/-- The grade-sixteen combination forces a stronger bound on the norm of 3.
This avoids solving for its valuation or bounding the ramification index. -/
private lemma final_conflict (hp : 0 < s) (hs : s < 1) (h₃ : ‖(3:K)‖ < 1)
    (h : ShortScaled x) (hw : Good s x wbound)
    (hei : ‖x.e*x.i‖ = s^6) : False := by
  have he2 : ‖(x.e*x.i)^2‖ = s^12 := by rw [norm_pow,hei,← pow_mul]
  have p : ‖(3:K)‖ < s^4 := by
    have hu : ‖(2240:K)‖ = 1 := by
      have h' := unit_three h₃ (-747)
      norm_num at h'
      exact h'
    have hc := compare_three hp hs h₃ h hw
    rw [norm_mul, he2, show (6720:K) = 3*2240 by norm_num,
      norm_mul, hu, mul_one, show 16 = 4+12 by rfl, pow_add] at hc
    exact (mul_lt_mul_iff_left₀ (pow_pos hp 12)).mp hc
  have a := zero_diff h.sixth (refine6 hp hs h₃ hw)
  have h12 : ‖12*x.t^2‖ < s^6 := by
    rw [show (12:K) = 3*(↑(4:ℕ):K) by norm_num, norm_mul, norm_mul]
    apply lt_of_lt_of_le _ (pow_le_pow_of_le_one hp.le hs.le (show 6 ≤ 4+4 by decide))
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_left (hw.t.pow 2).le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_natCast_le_one K 4)).trans_lt p) (pow_pos hp _))
  have hy := sub_lt a h12
  rw [add_sub_cancel_right,neg44_norm h₃] at hy
  have hy2 : ‖7000*x.y^2‖ < s^12 := by
    have h' := natmul_lt 7000 (has_lt hy |>.pow 2 |>.lt (by decide))
    push_cast at h'
    exact h'
  have ht : ‖336*x.t^4‖ < s^12 := by
    rw [show (336:K) = 3*(↑(112:ℕ):K) by norm_num, norm_mul, norm_mul,
      show 12 = 4+8 by rfl, pow_add]
    exact (mul_le_mul_of_nonneg_left (hw.t.pow 4).le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_natCast_le_one K 112)).trans_lt p) (pow_pos hp _))
  have h38 := sub_lt (compare_y hp hs h₃ h hw) (sub_lt ht hy2)
  have hu : ‖(38:K)‖ = 1 := by
    have h' := unit_three h₃ (-13)
    norm_num at h'
    exact h'
  rw [add_sub_cancel_left,norm_mul,hu,one_mul,he2] at h38
  exact lt_irrefl _ h38

private lemma rescale (hp : 0 < s) (hs : s < 1) (h₃ : ‖(3:K)‖ < 1)
    (h : ShortScaled x) (ht : ‖x.t‖ < 1) (hy : ‖x.y‖ < 1)
    (he : ‖x.e‖ ≤ s^3) (hr : ‖x.r‖ ≤ s^3) (hi : ‖x.i‖ ≤ s^3)
    (hei : ‖x.e*x.i‖ = s^6) : False := by
  let m := max ‖x.t‖ (s^2)
  have hm : 0 < m := (pow_pos hp _).trans_le (le_max_right _ _)
  have hm1 : m < 1 := max_lt ht (pow_lt_one₀ hp.le hs (by decide))
  obtain ⟨σ,hσ,hσ1,hσm⟩ := root (n:=2) (by decide) hm hm1
  have hsσ : s ≤ σ := le_of_sq_le_sq (by rw [hσm]; exact le_max_right _ _) hσ.le
  have hs3 := pow_le_pow_left₀ hp.le hsσ 3
  have htσ : ‖x.t‖ ≤ σ^2 := by rw [hσm]; exact le_max_left _ _
  have hpre : Good σ x wrescale :=
    ⟨has_le (hei.le.trans (pow_le_pow_left₀ hp.le hsσ 6)),
      has_le (he.trans hs3), has_le htσ, has_le (hr.trans hs3),
      has_lt (by simpa using hy), has_le (hi.trans hs3)⟩
  have hy' := zero_diff h.sixth (rescale6 hσ hσ1 h₃ hpre)
  rw [neg44_norm h₃] at hy'
  have hw : Good σ x wbound := ⟨hpre.ei,hpre.e,hpre.t,hpre.r,has_lt hy',hpre.i⟩
  apply final_conflict hσ hσ1 h₃ h hw
  apply peak hσ hσ1 h₃ h hw
  rcases le_total (s^2) ‖x.t‖ with ht'|ht'
  · left; rw [hσm]; exact (max_eq_left ht').symm
  · right; rw [hei, show 6 = 2*3 by rfl, pow_mul, pow_mul, hσm]
    exact congrArg (· ^ 3) (max_eq_right ht').symm

theorem nonunit_conflict {x : X K} (h₃ : ‖(3 : K)‖ < 1) (hs : Small x)
    (he : ‖x.e‖ < 1) (h : ShortScaled x) : False := by
  obtain ⟨_, ht, ht1, hr, hy, hi⟩ := hs
  let m := max (max ‖x.e * x.i‖ (‖x.i‖^2)) (max (‖x.r‖^2) (‖x.t‖^6))
  have hm : 0 < m := (pow_pos ht 6).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hm1 : m < 1 :=
    max_lt (max_lt (small_mul he.le hi) (pow_lt_one₀ (norm_nonneg _) hi (by decide)))
      (max_lt (pow_lt_one₀ (norm_nonneg _) hr (by decide)) (pow_lt_one₀ ht.le ht1 (by decide)))
  obtain ⟨s,hp,hs1,hm⟩ := root (n:=6) (by decide) hm hm1
  have h1 : ‖x.e * x.i‖ ≤ s ^ 6 := by rw [hm]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h2 : ‖x.i‖^2 ≤ s ^ 6 := by rw [hm]; exact (le_max_right _ _).trans (le_max_left _ _)
  have h3 : ‖x.r‖^2 ≤ s ^ 6 := by rw [hm]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h4 : ‖x.t‖ ≤ s := by
    apply le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) hp.le
    rw [hm]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hw : Good s x wpreNon :=
    ⟨has_le h1, has_lt (by simpa using he), has_le (by simpa using h4), has_le (half hp h3),
      has_lt (by simpa using hy), has_le (half hp h2)⟩
  have a := zero_diff h.sixth (preNon6 hp hs1 h₃ hw)
  rw [neg44_norm h₃] at a
  have hw' : Good s x wsmall := ⟨hw.ei,hw.e,hw.t,hw.r,has_lt a,hw.i⟩
  have b := zero_diff h.tenth (small10 hp hs1 h₃ hw')
  have c := zero_diff h.fourteenth (small14 hp hs1 h₃ hw')
  have d := zero_diff h.sixteenth (small16 hp hs1 h₃ hw')
  have t := sub_lt b d
  rw [add_sub_cancel_left, norm_pow] at t
  have hr' : ‖x.r‖^2 = s^6 := by
    by_contra! hne
    have hrr := lt_of_le_of_ne h3 hne
    have hrr' : ‖x.r^2‖ < s ^ 6 := by rwa [norm_pow]
    have hii := sub_lt d hrr'
    rw [add_sub_cancel_right,two_norm h₃,norm_pow] at hii
    have hei := sub_lt c (show ‖2 * x.r^2‖ < s^6 by rwa [two_norm h₃])
    rw [add_sub_cancel_left] at hei
    have hm' : m < s ^ 6 := max_lt (max_lt hei hii) (max_lt hrr t)
    exact lt_irrefl _ (hm ▸ hm' : m < m)
  have hi' : ‖x.i‖^2 = s^6 := by
    by_contra! hne
    have hii := lt_of_le_of_ne h2 hne
    have hrr := sub_lt d (show ‖2 * x.i^2‖ < s^6 by rwa [two_norm h₃,norm_pow])
    rw [add_sub_cancel_left, norm_pow, hr'] at hrr
    exact lt_irrefl _ hrr
  have hei : ‖x.e*x.i‖ = s^6 := by
    by_contra! hne
    have hrr := sub_lt c (lt_of_le_of_ne h1 hne)
    rw [add_sub_cancel_right,two_norm h₃,norm_pow,hr'] at hrr
    exact lt_irrefl _ hrr
  have he' : ‖x.e‖ ≤ s^3 := by
    have hieq : ‖x.i‖ = s^3 := by
      apply le_antisymm (half hp h2)
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
      rw [← pow_mul, hi', show 3 * 2 = 6 by decide]
    rw [norm_mul, hieq] at hei
    apply (mul_le_mul_iff_left₀ (pow_pos hp 3)).mp
    rw [hei, ← pow_add, show 3+3 = 6 by decide]
  exact rescale hp hs1 h₃ h ht1 hy he' (half hp h3) (half hp h2) hei

end Turns.Reversal.Shared.Ux
