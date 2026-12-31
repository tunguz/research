import Turns.ReversalSharedUxScaled

/-!
# Preliminary scale for the unit E chart

With E a unit, the sixth, eighth, tenth and fourteenth rows at the
single scale s⁶ = max(‖r‖², ‖i‖, ‖θ‖⁶) already give strict bounds on
the scaled r and i and force E to one of the two residue classes ±1.
This leaves the next weighted comparison in a neighbourhood of either point.
-/
namespace Turns.Reversal.Shared.Ux
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private def unitWeights (y : ℕ) : Weight :=
  ⟨⟨6,false⟩, ⟨0,false⟩, ⟨1,false⟩, ⟨3,false⟩, ⟨y,false⟩, ⟨6,false⟩⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem leading6 :
    L6.filterMap (Mon.keep (unitWeights 0) 2) = [⟨-44,0,0,0,1,0⟩, ⟨2,2,2,0,0,0⟩] := by
  decide +kernel

private theorem leading8 :
    L8.filterMap (Mon.keep (unitWeights 2) 4) = [⟨1,0,0,0,2,0⟩, ⟨2,2,4,0,0,0⟩] := by
  decide +kernel

private theorem leading10 :
    L10.filterMap (Mon.keep (unitWeights 2) 6) =
      [⟨1,0,0,2,0,0⟩, ⟨1,0,6,0,0,0⟩, ⟨2,2,6,0,0,0⟩] := by
  decide +kernel

private theorem leading14 :
    L14.filterMap (Mon.keep (unitWeights 2) 6) = [⟨2,0,0,2,0,0⟩, ⟨1,1,0,0,0,1⟩] := by
  decide +kernel

omit [IsUltrametricDist K] in
private lemma strict_mul {s : ℝ} {x y : K} {a b : ℕ} (hs : 0 < s)
    (hx : ‖x‖ < s^a) (hy : ‖y‖ ≤ s^b) : ‖x*y‖ < s^(a+b) := by
  rw [norm_mul,pow_add]
  exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hx (pow_pos hs _))

private theorem small_y {x : X K} {s : ℝ} (hp : 0 < s) (hs : s < 1)
    (h₃ : ‖(3:K)‖ < 1) (he : ‖x.e‖ = 1)
    (hw : Good s x (unitWeights 0)) (hf : ShortScaled x) :
    ‖x.y‖ ≤ s^2 ∧ ‖x.y - x.e^2 * x.t^2‖ < s^2 := by
  have h6 := discard hp hs h₃ hw 2 L6
  rw [leading6] at h6
  have a : ‖-44 * x.y + 2 * (x.e^2 * x.t^2)‖ < s^2 := by
    convert zero_diff hf.sixth h6 using 2
    norm_num [eval, Mon.eval, Mon.bare]
  have ht : ‖x.t‖ ≤ s := by simpa [unitWeights] using hw.t.le
  have het : ‖x.e^2 * x.t^2‖ ≤ s^2 := by
    rw [norm_mul,norm_pow,norm_pow,he,one_pow,one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ht _
  have hy : ‖x.y‖ ≤ s^2 := by
    have b := (norm_add_le_max _ _).trans
      (max_le a.le (by rwa [norm_neg,two_norm h₃] : ‖-(2 * (x.e^2 * x.t^2))‖ ≤ s^2))
    rwa [← sub_eq_add_neg,add_sub_cancel_right,neg44_norm h₃] at b
  have hy3 : ‖(45:K) * x.y‖ < s^2 := by
    have hl : ‖(45:K)‖ < s^0 := by
      rw [show (45:K) = 3 * (↑(15:ℕ) : K) by norm_num, pow_zero]
      exact mul_small h₃ (norm_natCast_le_one K _)
    exact strict_mul hp hl hy
  have ht3 : ‖(3:K) * (x.e^2 * x.t^2)‖ < s^2 :=
    strict_mul hp (by rwa [pow_zero] : ‖(3:K)‖ < s^0) het
  refine ⟨hy,?_⟩
  rw [show x.y - x.e^2 * x.t^2 =
      -44*x.y + 2*(x.e^2*x.t^2) + 45*x.y - 3*(x.e^2*x.t^2) by ring]
  exact sub_lt (add_lt a hy3) ht3

private theorem eighth_control {x : X K} {s : ℝ} (hp : 0 < s) (hs : s < 1)
    (h₃ : ‖(3:K)‖ < 1) (he : ‖x.e‖ = 1)
    (hw : Good s x (unitWeights 2)) (hf : ShortScaled x)
    (hy : ‖x.y - x.e^2 * x.t^2‖ < s^2) :
    ‖(x.e^2-1)*x.t^4‖ < s^4 := by
  have h8 := discard hp hs h₃ hw 4 L8
  rw [leading8] at h8
  have a : ‖x.y^2 + 2 * (x.e^2 * x.t^4)‖ < s^4 := by
    convert zero_diff hf.eighth h8 using 2
    norm_num [eval, Mon.eval, Mon.bare]
  have ht : ‖x.t‖ ≤ s := by simpa [unitWeights] using hw.t.le
  have het (n : ℕ) : ‖x.e^2 * x.t^n‖ ≤ s^n := by
    rw [norm_mul,norm_pow,norm_pow,he,one_pow,one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ht _
  have b : ‖x.y + x.e^2 * x.t^2‖ ≤ s^2 :=
    (norm_add_le_max _ _).trans (max_le hw.y.le (het 2))
  have c : ‖(3:K)*(x.e^2*x.t^4)‖ < s^4 :=
    strict_mul hp (by rwa [pow_zero] : ‖(3:K)‖ < s^0) (het 4)
  have d := sub_lt (sub_lt a c) (strict_mul hp hy b)
  rw [show x.y^2 + 2*(x.e^2*x.t^4) - 3*(x.e^2*x.t^4) -
       (x.y - x.e^2*x.t^2)*(x.y + x.e^2*x.t^2) = x.e^2 * ((x.e^2-1)*x.t^4) by ring,
       norm_mul,norm_pow,he,one_pow,one_mul] at d
  exact d

private theorem strict_ri {x : X K} {s : ℝ} (hp : 0 < s) (hs : s < 1)
    (h₃ : ‖(3:K)‖ < 1) (he : ‖x.e‖ = 1)
    (hw : Good s x (unitWeights 2)) (hf : ShortScaled x)
    (he4 : ‖(x.e^2-1)*x.t^4‖ < s^4) :
    ‖x.r‖^2 < s^6 ∧ ‖x.i‖ < s^6 := by
  have h10 := discard hp hs h₃ hw 6 L10
  have h14 := discard hp hs h₃ hw 6 L14
  rw [leading10] at h10
  rw [leading14] at h14
  have a : ‖x.r^2 + x.t^6 + 2 * (x.e^2 * x.t^6)‖ < s^6 := by
    convert zero_diff hf.tenth h10 using 2
    norm_num [eval, Mon.eval, Mon.bare]
    ring
  have b : ‖2*x.r^2 + x.e*x.i‖ < s^6 := by
    convert zero_diff hf.fourteenth h14 using 2
    norm_num [eval, Mon.eval, Mon.bare]
  have ht : ‖x.t‖ ≤ s := by simpa [unitWeights] using hw.t.le
  have het : ‖x.e^2 * x.t^6‖ ≤ s^6 := by
    rw [norm_mul,norm_pow,norm_pow,he,one_pow,one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ht _
  have c : ‖(3:K)*(x.e^2*x.t^6)‖ < s^6 :=
    strict_mul hp (by rwa [pow_zero] : ‖(3:K)‖ < s^0) het
  have d := strict_mul hp he4 (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ht _
    : ‖x.t^2‖ ≤ s^2)
  have hr : ‖x.r^2‖ < s^6 := by
    rw [show x.r^2 = x.r^2 + x.t^6 + 2 * (x.e^2 * x.t^6) - 3*(x.e^2*x.t^6) +
      (x.e^2-1)*x.t^4*x.t^2 by ring]
    exact add_lt (sub_lt a c) d
  have hi := sub_lt b (by rwa [two_norm h₃] : ‖2*x.r^2‖ < s^6)
  rw [add_sub_cancel_left,norm_mul,he,one_mul] at hi
  rw [norm_pow] at hr
  exact ⟨hr,hi⟩

theorem unit_pre {x : X K} (h₃ : ‖(3:K)‖ < 1) (h : Small x) (hh : ‖x.e‖ = 1)
    (hf : ShortScaled x) :
    ‖x.r‖ < ‖x.t‖^3 ∧ ‖x.i‖ < ‖x.t‖^6 ∧ ‖x.y / x.t^2 - 1‖ < 1 ∧
      (‖x.e-1‖ < 1 ∨ ‖x.e+1‖ < 1) := by
  obtain ⟨_,ht,ht1,hr,hy,hi⟩ := h
  let m := max (max ‖x.i‖ (‖x.r‖^2)) (‖x.t‖^6)
  have hm : 0 < m := (pow_pos ht 6).trans_le (le_max_right _ _)
  have hm1 : m < 1 := max_lt (max_lt hi (pow_lt_one₀ (norm_nonneg _) hr (by decide)))
    (pow_lt_one₀ ht.le ht1 (by decide))
  obtain ⟨s,hp,hs,hsm⟩ := root (n:=6) (by decide) hm hm1
  have hi' : ‖x.i‖ ≤ s^6 := by rw [hsm]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hr' : ‖x.r‖ ≤ s^3 :=
    half hp (by rw [hsm]; exact (le_max_right _ _).trans (le_max_left _ _))
  have ht' : ‖x.t‖ ≤ s :=
    le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) hp.le (by rw [hsm]; exact le_max_right _ _)
  have hw (k : ℕ) (hk : ‖x.y‖ ≤ s^k) : Good s x (unitWeights k) :=
    ⟨has_le (by rwa [norm_mul,hh,one_mul]), has_le (by simpa using hh.le),
     has_le (by simpa using ht'), has_le hr', has_le hk, has_le hi'⟩
  obtain ⟨hy2,hy'⟩ := small_y hp hs h₃ hh (hw 0 (by simpa using hy.le)) hf
  have he4 := eighth_control hp hs h₃ hh (hw 2 hy2) hf hy'
  obtain ⟨hr2,hi2⟩ := strict_ri hp hs h₃ hh (hw 2 hy2) hf he4
  have hst : s = ‖x.t‖ := by
    apply le_antisymm _ ht'
    apply le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) ht.le
    have hu := max_lt hi2 hr2
    by_contra! hn
    exact (lt_irrefl (s^6)) ((max_lt hu hn).trans_eq' hsm.symm)
  subst s
  have he1 : ‖x.e^2 - 1‖ < 1 := by
    rw [norm_mul,norm_pow] at he4
    exact (mul_lt_mul_iff_left₀ (pow_pos ht 4)).mp (by rwa [one_mul])
  have hy1 : ‖x.y/x.t^2 - 1‖ < 1 := by
    have hn := pow_ne_zero 2 (norm_pos_iff.mp ht)
    have a : ‖x.y/x.t^2 - x.e^2‖ < 1 := by
      rw [div_sub' hn, mul_comm (x.t^2) (x.e^2), norm_div, norm_pow, div_lt_one (pow_pos ht _)]
      exact hy'
    rw [show x.y/x.t^2 - 1 = (x.y/x.t^2 - x.e^2) + (x.e^2 - 1) by ring]
    exact add_lt a he1
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (pow_nonneg ht.le _) ?_, hi2,hy1,?_⟩
  · rwa [←pow_mul]
  · rw [show x.e^2-1 = (x.e-1)*(x.e+1) by ring,norm_mul] at he1
    by_contra! hx
    exact (not_le.mpr he1) (one_le_mul_of_one_le_of_one_le hx.1 hx.2)

end Turns.Reversal.Shared.Ux
