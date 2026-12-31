import Turns.ReversalSharedUbDiff

/-!
# Corrected low differences and the two decisive high forms

Use `T` for the norm of the grading parameter. The proof needs no root
of any parameter inside the valued field. The auxiliary polynomials A, B
and C remove the low terms in the differences ending at orders 18 and 20.
The terms removed cannot compete with a hypothetical large target at order
32 or 34. The pressure entries from order 22 onwards enter only through
their integrality.
-/

namespace Turns.Reversal.Ub
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {P : ℕ → K} {D y : K} {T : ℝ}

structure Corrected (P : ℕ → K) (D : K) (T : ℝ) : Prop where
  bounds : ∃ A B C : K, ‖A‖ ≤ ‖D‖^4 * T^4 ∧ ‖B‖ ≤ ‖D‖^4 * T^2 ∧
    ‖C‖ ≤ ‖D‖^5 * T^4 ∧
    ‖2 * six D P 1 - (A * P 0 + B * (2*D^2*P 0 - P 2))‖ < T^12 ∧
    ‖six D P 2 - C * P 0‖ ≤ T^12

private lemma strict_pow {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    {m n : ℕ} (hmn : m < n) : x^n < x^m :=
  (pow_le_pow_of_le_one hx.le hx'.le (show m+1 ≤ n by omega)).trans_lt
    (by rw [pow_succ]; exact mul_lt_of_lt_one_right (by positivity) hx')

omit [IsUltrametricDist K] in
private lemma small_A {A : K} {M : ℝ} (ha : ‖A‖ ≤ ‖D‖^4 * T^4)
    (hp : 0 < ‖P 0‖) (ht : 0 < T) (ht' : T < 1) (hy : T ≤ ‖y‖)
    (hd : ‖D‖ ≤ M) (hm : ‖y‖ ≤ M) :
    ‖A * P 0‖ < ‖P 0‖ * ‖y‖ * M^6 := by
  have hM := ht.trans_le (hy.trans hm)
  rw [norm_mul, mul_comm ‖A‖, mul_assoc]
  apply mul_lt_mul_of_pos_left _ hp
  calc
    ‖A‖ ≤ ‖D‖ ^ 4 * T ^ 4 := ha
    _ ≤ M ^ 4 * T ^ 4 := by gcongr
    _ < M ^ 4 * T ^ 3 := mul_lt_mul_of_pos_left (strict_pow ht ht' (by decide)) (by positivity)
    _ = T * T^2 * M^4 := by ring
    _ ≤ ‖y‖ * M^2 * M^4 := by have := hy.trans hm; gcongr
    _ = _ := by ring

omit [IsUltrametricDist K] in
private lemma small_C {C : K} {M : ℝ} (hc : ‖C‖ ≤ ‖D‖^5 * T^4)
    (hp : 0 < ‖P 0‖) (ht : 0 < T) (ht' : T < 1) (hy : T ≤ ‖y‖)
    (hd : ‖D‖ ≤ M) (hm : ‖y‖ ≤ M) :
    ‖C * P 0‖ < ‖P 0‖ * ‖y‖^2 * M^6 := by
  have hM := ht.trans_le (hy.trans hm)
  rw [norm_mul, mul_comm ‖C‖, mul_assoc]
  apply mul_lt_mul_of_pos_left _ hp
  calc
    ‖C‖ ≤ ‖D‖ ^ 5 * T ^ 4 := hc
    _ ≤ M ^ 5 * T ^ 4 := by gcongr
    _ < M ^ 5 * T ^ 3 := mul_lt_mul_of_pos_left (strict_pow ht ht' (by decide)) (by positivity)
    _ = T^2 * T * M^5 := by ring
    _ ≤ ‖y‖^2 * M * M^5 := by have := hy.trans hm; gcongr
    _ = _ := by ring

private lemma small_B {B : K} {M : ℝ} (hb : ‖B‖ ≤ ‖D‖^4 * T^2)
    (hp : 0 < ‖P 0‖) (ht : 0 < T) (ht' : T < 1) (hy : T ≤ ‖y‖)
    (hd : ‖D‖ ≤ M) (hm : ‖y‖ ≤ M) (hP : Matches P y) :
    ‖B * (2*D^2*P 0 - P 2)‖ < ‖P 0‖ * ‖y‖ * M^6 := by
  have hM := ht.trans_le (hy.trans hm)
  have h2 : ‖(2 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have hu : ‖2*D^2*P 0 - P 2‖ ≤ M^2 * ‖P 0‖ := by
    rw [sub_eq_add_neg]
    apply add_le
    · rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity) h2).trans
        (pow_le_pow_left₀ (norm_nonneg _) hd _)) hp.le
    · rw [norm_neg, hP 2, norm_mul, norm_mul, norm_pow, mul_comm (M^2)]
      exact (mul_le_of_le_one_right (by positivity) (norm_intCast_le_one K _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm _) hp.le)
  rw [norm_mul]
  calc
    _ ≤ (‖D‖^4 * T^2) * (M^2 * ‖P 0‖) := mul_le_mul hb hu (norm_nonneg _) (by positivity)
    _ ≤ (M^4 * T^2) * (M^2 * ‖P 0‖) := by gcongr
    _ = T^2 * (‖P 0‖ * M^6) := by ring
    _ < ‖y‖ * (‖P 0‖ * M^6) := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact (show T^2 < T by simpa using strict_pow ht ht' (show 1 < 2 by decide)).trans_le hy
    _ = _ := by ring

theorem high_bound (h₃ : ‖(3 : K)‖ < 1) (hd : ‖D‖ < 1) (hy : 0 < ‖y‖)
    (hy' : ‖y‖ ≤ 1) (ht : 0 < T) (ht' : T < 1) (hP : Matches P y)
    (h4 : ‖P 0‖ ≤ T^4) (h : Corrected P D T) :
    ‖P 0‖ * ‖y‖^8 * (max ‖D‖ ‖y‖)^6 < T^12 := by
  let M := max ‖D‖ ‖y‖
  have hdM : ‖D‖ ≤ M := le_max_left _ _
  have hyM : ‖y‖ ≤ M := le_max_right _ _
  have hM := hy.trans_le hyM
  have hM' : M ≤ 1 := max_le hd.le hy'
  by_contra! hbad
  have hp : 0 < ‖P 0‖ := (norm_nonneg _).lt_of_ne fun he => by
    rw [← he, zero_mul, zero_mul] at hbad
    exact (pow_pos ht 12).not_ge hbad
  have hbase : T^12 ≤ ‖P 0‖ * ‖y‖^8 * M^6 := hbad
  have htY : T ≤ ‖y‖ := by
    have hle : T^4 * T^8 ≤ T^4 * ‖y‖^8 := by
      rw [← pow_add]
      exact hbase.trans ((mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hM.le hM')).trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hy.le
      (le_of_mul_le_mul_left hle (pow_pos ht 4))
  obtain ⟨A,B,C,ha,hb,hc,h18,h20⟩ := h.bounds
  rcases dominant h₃ hd hy with hw|⟨hw,hy1⟩
  · have hnorm : ‖2 * six D P 1‖ = ‖P 0‖ * ‖y‖ * M^6 := by
      rw [norm_mul, Turns.Leading.norm_two h₃, one_mul, hP.difference, norm_mul, norm_mul,
        pow_one, hw]
    have hl : T^12 ≤ ‖P 0‖ * ‖y‖ * M^6 :=
      hbase.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_of_le_one hy.le hy' (show 1 ≤ 8 by decide)) hp.le) (by positivity))
    have hbnd := add_lt (small_A ha hp ht ht' htY hdM hyM)
      (small_B hb hp ht ht' htY hdM hyM hP)
    have hh := add_lt (h18.trans_le hl) hbnd
    rw [sub_add_cancel] at hh
    exact hnorm.not_lt hh
  · have hnorm : ‖six D P 2‖ = ‖P 0‖ * ‖y‖^2 * M^6 := by
      rw [hP.difference, norm_mul, norm_mul, norm_pow, hw]
    have hl : T^12 < ‖P 0‖ * ‖y‖^2 * M^6 :=
      hbase.trans_lt (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (strict_pow hy hy1 (by decide)) hp) (by positivity))
    have hh := add_lt (h20.trans_lt hl) (small_C hc hp ht ht' htY hdM hyM)
    rw [sub_add_cancel] at hh
    exact hnorm.not_lt hh

lemma high_small (h₃ : ‖(3 : K)‖ < 1) (hd : ‖D‖ < 1) (hy : 0 < ‖y‖)
    (hy' : ‖y‖ ≤ 1) (ht : 0 < T) (ht' : T < 1) (hP : Matches P y)
    (h4 : ‖P 0‖ ≤ T^4) (h : Corrected P D T) (k : ℕ) (hk : 8 ≤ k) :
    ‖six D P k‖ < T^12 := by
  rw [hP.difference, norm_mul, norm_mul, norm_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.le hy' hk)
    (norm_nonneg _)) (norm_W D y k) (norm_nonneg _) (by positivity)).trans_lt
      (high_bound h₃ hd hy hy' ht ht' hP h4 h)

lemma both_small {r j : K} (h₃ : ‖(3 : K)‖ < 1) (ht : 0 < T)
    (h32 : ‖r^4 + 2 * j^2‖ < T^12)
    (h34 : ‖2 * r^2 * j‖ < T^12) :
    ‖r‖ < T^3 ∧ ‖j‖ < T^6 := by
  rw [norm_mul, norm_mul, norm_pow, Turns.Leading.norm_two h₃, one_mul] at h34
  have hnn : 0 ≤ T^6 := by positivity
  have hrj : ‖r‖^2 < T^6 ∨ ‖j‖ < T^6 := by
    by_contra! hc
    have hh := mul_le_mul hc.1 hc.2 hnn (by positivity)
    rw [← pow_add] at hh
    exact h34.not_ge hh
  rcases hrj with hr|hj
  · have hu : ‖r^4‖ < T^12 := by
      rw [norm_pow, show (4:ℕ) = 2*2 by decide, pow_mul]
      exact (pow_lt_pow_left₀ hr (by positivity) (show 2 ≠ 0 by decide)).trans_eq
        (by ring)
    have hv := sub_lt h32 hu
    rw [add_sub_cancel_left, norm_mul, norm_pow, Turns.Leading.norm_two h₃, one_mul] at hv
    exact ⟨lt_of_pow_lt_pow_left₀ 2 (by positivity) (hr.trans_eq (by ring)),
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (hv.trans_eq (by ring))⟩
  · have hu : ‖2*j^2‖ < T^12 := by
      rw [norm_mul, norm_pow, Turns.Leading.norm_two h₃, one_mul]
      exact (pow_lt_pow_left₀ hj (by positivity) (show 2 ≠ 0 by decide)).trans_eq
        (by ring)
    have hv := sub_lt h32 hu
    rw [add_sub_cancel_right, norm_pow] at hv
    exact ⟨lt_of_pow_lt_pow_left₀ 4 (by positivity) (hv.trans_eq (by ring)), hj⟩

end Turns.Reversal.Ub
