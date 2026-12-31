import Turns.ReversalSharedUbApprox

/-!
# The shared-eigenvalue case with ub = 1

The order-18 and order-20 corrections give control even if D has much
larger norm than t. If the pressure scale has norm greater than one the
Euler congruence at order 36 supplies a direct replacement. Thus the
finite moment obstruction holds without an all-orders support assumption
or an a priori upper bound on that scale.
-/

namespace Turns.Reversal.Ub
open Shared.Ux (Mon X eval discard Good has_lt has_le)
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {x : X K} {T : ℝ} {P : ℕ → K}

omit [IsUltrametricDist K] in
private lemma Setup.small (h : Setup T x P) {u : K} {m n : ℕ}
    (hu : ‖u‖ ≤ ‖x.e‖^m*T^n) : ‖u‖ ≤ 1 :=
  hu.trans ((mul_le_of_le_one_left (pow_nonneg h.ht.le n)
    (pow_le_one₀ (norm_nonneg _) h.hd.le)).trans (pow_le_one₀ h.ht.le h.ht'.le))

private lemma Setup.target20 (h : Setup T x P) :
    ‖eval x (form R20)‖ ≤ T^12 := by
  have hr : ‖x.r‖ ≤ T^3 := h.good.r.le
  have hj : ‖x.i‖ ≤ T^6 := h.good.i.le
  have ht : ‖x.t‖ ≤ T := by
    have he : ‖x.t‖ ≤ T^1 := h.good.t.le
    rwa [pow_one] at he
  rw [c20]
  simp only [eval, Mon.eval, Mon.bare, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil,add_zero,pow_zero,one_mul,mul_one,Int.cast_ofNat,Int.cast_one]
  apply add_le
  · rw [norm_mul,Leading.norm_two h.h₃,one_mul,norm_mul,norm_pow,norm_pow]
    apply le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht 6)
      (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by positivity) (by positivity))
    exact le_of_eq (by ring)
  · apply add_le
    · rw [norm_mul,Leading.norm_two h.h₃,one_mul,norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hj 2).trans_eq (by ring)
    · rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hr 4).trans_eq (by ring)

theorem Setup.corrected (h : Setup T x P) : Corrected P x.e T := by
  refine ⟨eval x A, eval x B, eval x C, h.A_le, h.B_le, h.C_le, ?_, ?_⟩
  · have he := h.reduce R18
    rw [c18,eval_R18,show eval x [] = 0 by simp [eval]] at he
    have h₂ := (Leading.norm_two h.h₃).le
    have hD : ‖2*x.e^2‖ ≤ 1 := by
      rw [norm_mul,Leading.norm_two h.h₃,one_mul,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) h.hd.le
    have hp := h.close 0 (by decide)
    have hb := ((hp.mul hD).sub (h.close 2 (by decide))).mul (h.small h.B_le)
    exact ((((h.comp 1 (by decide)).mul h₂).sub
      ((hp.mul (h.small h.A_le)).add hb)).trans he).zero
  · have he := h.reduce R20
    rw [eval_R20] at he
    have hc := (h.close 0 (by decide)).mul (h.small h.C_le)
    have he' := ((h.comp 2 (by decide)).sub hc).trans he
    exact of_sub_le (le_of_lt he') h.target20

theorem Setup.four (h : Setup T x P) : ‖P 0 - x.t^4‖ < T^4 := by
  rw [h.heq 0 (by decide)]
  have he := discard h.ht h.ht' h.h₃ h.good 4 p4
  rw [c4] at he
  simp only [eval, Mon.eval, Mon.bare, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil,add_zero,pow_zero,one_mul,mul_one,Int.cast_one] at he
  exact he

theorem Setup.toHigh (h : Setup T x P) : High P x.e x.r x.i T := by
  refine ⟨h.corrected,of_sub_le h.four.le ?_,?_,?_,?_⟩
  · have ht : ‖x.t‖ ≤ T^1 := h.good.t.le
    rw [pow_one] at ht
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ht 4
  · have he := h.high 8 (by decide)
    rw [c32] at he
    simpa only [Close, eval, Mon.eval, Mon.bare, List.map_cons, List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,pow_zero,one_mul,mul_one,Int.cast_ofNat,
      Int.cast_one] using he
  · have he := h.high 9 (by decide)
    rw [c34] at he
    simpa only [Close, eval, Mon.eval, Mon.bare, List.map_cons, List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,pow_zero,pow_one,one_mul,mul_one,Int.cast_ofNat,
      mul_assoc] using he
  · have he := h.high 10 (by decide)
    rw [c36,show eval x [] = 0 by simp [eval]] at he
    exact he.zero

theorem Setup.toLow (h : Setup T x P) (hr : ‖x.r‖ < T^3) (hj : ‖x.i‖ < T^6) :
    Low P x.e x.t x.r x.i T := by
  have hg : Good T x w' := ⟨h.good.ei,h.good.e,h.good.t,has_lt hr,h.good.y,has_lt hj⟩
  refine ⟨h.four,?_,?_,?_⟩
  · rw [h.heq 1 (by decide)]
    have he := discard h.ht h.ht' h.h₃ h.good 6 p6
    rw [c6] at he
    simp only [eval, Mon.eval, Mon.bare, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil,add_zero,pow_zero,one_mul,mul_one,Int.cast_ofNat] at he
    exact he
  · rw [h.heq 2 (by decide)]
    have he := discard h.ht h.ht' h.h₃ hg 8 p8
    rw [c8] at he
    have e : eval x [⟨-16,3,0,2,0,0⟩] = -16*x.e^3*x.r^2 := by
      simp [eval,Mon.eval,Mon.bare,mul_assoc]
    rw [e] at he
    exact he
  · rw [h.heq 3 (by decide)]
    have he := discard h.ht h.ht' h.h₃ hg 9 p10
    rw [c10] at he
    have e : eval x [⟨-240,1,2,2,0,0⟩,⟨120,2,2,0,0,1⟩,⟨-20,4,0,2,0,0⟩] =
        -20*x.e^4*x.r^2 + 120*x.t^2*x.e^2*x.i - 240*x.t^2*x.e*x.r^2 := by
      simp [eval,Mon.eval,Mon.bare]
      ring
    rw [e] at he
    exact he

/-- Unit-b chart impossibility. The pressure rows are indexed by k = n/2 - 2.
The coordinates are the scale t, D = ux, r and the shifted j = i - 2tr. -/
theorem no_chart {D t r j y : K} (h₃ : ‖(3 : K)‖ < 1) (hd : ‖D‖ < 1)
    (ht : 0 < ‖t‖) (ht1 : ‖t‖ < 1) (hr : ‖r‖ < 1) (hj : ‖j‖ < 1)
    (hy : 0 < ‖y‖)
    (h : ∀ k : ℕ, k ≤ 16 → row D t r j k =
       row D t r j 0 * y ^ k * (Pressure.z (2*k+4) : K)) : False := by
  let P (k : ℕ) := row D t r j 0 * y ^ k * (Pressure.z (2*k+4) : K)
  have hP : Matches P y := by
    intro k
    have h0 : P 0 = row D t r j 0 := (h 0 (by decide)).symm
    rw [h0]
  obtain ⟨T,hT,hT1,het,her,hej,he⟩ := choose_scale ht ht1 hr hj
  have hg : Good T ⟨D,t,r,0,j⟩ w := by
    refine ⟨has_lt ?_,has_lt ?_,has_le ?_,has_le her,has_le ?_,has_le hej⟩
    · change ‖D*j‖ < T^6
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hej (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos hT _) hd)
    · simpa using hd
    · simpa using het
    · simp
  have hs : Setup T ⟨D,t,r,0,j⟩ P := ⟨h₃,hT,hT1,hd,hg,fun k hk => (h k hk).symm⟩
  obtain ⟨hr',hj'⟩ := high_strict h₃ hT hT1 hy hd hP hs.toHigh
  exact no_low h₃ hT hT1 (he hr' hj') hr' hj' hd hP (hs.toLow hr' hj')

end Turns.Reversal.Ub
