import Turns.ReversalSharedUbCheck

/-!
# Transport of the weighted identities from truncated to full rows

The truncated differences are computed after dropping all terms strictly
smaller than T^12. Each operation needed to compare the two sides of the
corrected identities is contractive in this precision.
-/
namespace Turns.Reversal.Ub
open Shared.Ux (Mon X eval discard Good)
open IsUltrametricDist
variable {K : Type*} [NormedField K]
variable {x : X K} {T : ℝ} {P : ℕ → K}

def Close (T : ℝ) (a b : K) := ‖a-b‖ < T^12

theorem Close.mul {u v z : K} (h : Close T u v) (h' : ‖z‖ ≤ 1) :
    Close T (z*u) (z*v) := by
  rw [Close, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h').trans_lt h

def approx (x : X K) (k : ℕ) := eval x (cut k)

lemma eval_diff (x : X K) (k : ℕ) : eval x (diff k) = six x.e (approx x) k := by
  simp only [diff, eval_append, eval_scale, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    six, approx]
  ring

lemma eval_R18 (x : X K) :
    eval x R18 = 2 * six x.e (approx x) 1 -
    (eval x A * approx x 0 + eval x B * (2*x.e^2*approx x 0 - approx x 2)) := by
  rw [R18,eval_append,eval_append,eval_scale,eval_scale,eval_scale,eval_mulP,eval_mulP,
    eval_append,eval_scale,eval_scale,eval_diff]
  simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, approx]
  ring

lemma eval_R20 (x : X K) :
    eval x R20 = six x.e (approx x) 2 - eval x C * approx x 0 := by
  rw [R20,eval_append,eval_scale,eval_mulP,eval_diff]
  simp only [Int.cast_one, Int.cast_neg, approx]
  ring

variable [IsUltrametricDist K]

theorem Close.add {u v r s : K} (h : Close T u v) (h' : Close T r s) :
    Close T (u+r) (v+s) := by
  rw [Close, add_sub_add_comm]
  exact add_lt h h'

theorem Close.sub {u v r s : K} (h : Close T u v) (h' : Close T r s) :
    Close T (u-r) (v-s) := by
  rw [Close, sub_sub_sub_comm]
  exact sub_lt h h'

theorem Close.trans {u v r : K} (h : Close T u v) (h' : Close T v r) :
    Close T u r := by
  rw [Close, ← sub_add_sub_cancel u v r]
  exact add_lt h h'

omit [IsUltrametricDist K] in
theorem Close.zero {u : K} (h : Close T u 0) : ‖u‖ < T^12 := by
  rwa [Close,sub_zero] at h

private lemma small (n : ℕ) {a : K} (h : ‖a‖ ≤ 1) : ‖(n:K)*a‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K _)).trans h

omit [IsUltrametricDist K] in
private lemma small_pow {a : K} (h : ‖a‖ ≤ 1) (d : ℕ) : ‖a^d‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h

structure Setup (T : ℝ) (x : X K) (P : ℕ → K) : Prop where
  h₃ : ‖(3 : K)‖ < 1
  ht : 0 < T
  ht' : T < 1
  hd : ‖x.e‖ < 1
  good : Good T x w
  heq : ∀ k : ℕ, k ≤ 16 → P k = eval x (raw k)

theorem Setup.close (h : Setup T x P) (k : ℕ) (hk : k ≤ 16) :
    Close T (P k) (approx x k) := by
  rw [Close,h.heq k hk,approx,←cut_eq]
  exact discard h.ht h.ht' h.h₃ h.good 12 _

theorem Setup.comp (h : Setup T x P) (k : ℕ) (hk : k ≤ 10) :
    Close T (six x.e P k) (six x.e (approx x) k) := by
  have hd := h.hd.le
  have h₀ := (h.close k (by omega)).mul (small_pow hd 6)
  have h₁ := (h.close (k+1) (by omega)).mul (small 6 (small_pow hd 5))
  have h₂ := (h.close (k+2) (by omega)).mul (small 15 (small_pow hd 4))
  have h₃ := (h.close (k+3) (by omega)).mul (small 20 (small_pow hd 3))
  have h₄ := (h.close (k+4) (by omega)).mul (small 15 (small_pow hd 2))
  have h₅ := (h.close (k+5) (by omega)).mul (small 6 hd)
  have h₆ := h.close (k+6) (by omega)
  simpa only [Nat.cast_ofNat, six] using
    (((((h₀.sub h₁).add h₂).sub h₃).add h₄).sub h₅).add h₆

theorem Setup.reduce (h : Setup T x P) (p : Poly) :
    Close T (eval x p) (eval x (form p)) := by
  have he := discard h.ht h.ht' h.h₃ h.good 12 (collect p)
  rw [eval_collect] at he
  exact he

theorem Setup.high (h : Setup T x P) (k : ℕ) (hk : k ≤ 10) :
    Close T (six x.e P k) (eval x (form (diff k))) := by
  have hh := h.reduce (diff k)
  rw [eval_diff] at hh
  exact (h.comp k hk).trans hh

theorem Setup.A_le (h : Setup T x P) : ‖eval x A‖ ≤ ‖x.e‖^4*T^4 := by
  have ha := discard h.ht h.ht' h.h₃ h.good 4 a
  rw [ca,show eval x [] = 0 by simp [eval],sub_zero] at ha
  rw [A,eval_scale,Int.cast_one,one_mul,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left ha.le (by positivity)

theorem Setup.B_le (h : Setup T x P) : ‖eval x B‖ ≤ ‖x.e‖^4*T^2 := by
  have hb := discard h.ht h.ht' h.h₃ h.good 2 b
  rw [cb] at hb
  simp only [eval, Mon.eval, Mon.bare, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil,add_zero,pow_zero,one_mul,mul_one,Int.cast_ofNat] at hb
  have ht : ‖x.t‖ ≤ T := by
    have he : ‖x.t‖ ≤ T^1 := h.good.t.le
    rwa [pow_one] at he
  have hbt : ‖2*x.t^2‖ ≤ T^2 := by
    rw [norm_mul,Leading.norm_two h.h₃,one_mul,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ht _
  rw [B,eval_scale,Int.cast_one,one_mul,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (of_sub_le hb.le hbt) (by positivity)

theorem Setup.C_le (h : Setup T x P) : ‖eval x C‖ ≤ ‖x.e‖^5*T^4 := by
  have hc := discard h.ht h.ht' h.h₃ h.good 4 c
  rw [cc,show eval x [] = 0 by simp [eval],sub_zero] at hc
  rw [C,eval_scale,Int.cast_one,one_mul,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left hc.le (by positivity)

end Turns.Reversal.Ub
