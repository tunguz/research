import Turns.ReversalSharedUxData

/-! # The scaled shared chart ux = 1

The weights of the normalized recurrences are derived from maxima of real
norms. This proof applies in ramified extensions, also when E, I or R is zero.
-/
namespace Turns.Reversal.Shared.Ux
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- All post-shift tests use only rows of degrees six through sixteen. -/
structure ShortScaled (x : X K) : Prop where
  sixth : eval x L6 = 0
  eighth : eval x L8 = 0
  tenth : eval x L10 = 0
  twelfth : eval x L12 = 0
  fourteenth : eval x L14 = 0
  sixteenth : eval x L16 = 0

def Small (x : X K) : Prop :=
  ‖x.e‖ ≤ 1 ∧ 0 < ‖x.t‖ ∧ ‖x.t‖ < 1 ∧ ‖x.r‖ < 1 ∧ ‖x.y‖ < 1 ∧ ‖x.i‖ < 1

theorem root {n : ℕ} {m : ℝ} (hn : n ≠ 0) (hm : 0 < m) (hm1 : m < 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s^n = m := by
  have h := Real.rpow_inv_natCast_pow hm.le hn
  exact ⟨_, Real.rpow_pos_of_pos hm _, lt_of_pow_lt_pow_left₀ n zero_le_one
    (by rw [h,one_pow]; exact hm1), h⟩

omit [IsUltrametricDist K] in
lemma zero_diff {z w : K} {m : ℝ} (hz : z = 0) (hw : ‖z - w‖ < m) :
    ‖w‖ < m := by rwa [hz,zero_sub,norm_neg] at hw

lemma two_norm (h₃ : ‖(3 : K)‖ < 1) (z : K) :
    ‖2 * z‖ = ‖z‖ := by rw [norm_mul, Leading.norm_two h₃, one_mul]

lemma neg44_norm (h₃ : ‖(3 : K)‖ < 1) (z : K) :
    ‖-44 * z‖ = ‖z‖ := by
  have h : ‖(-44 : K)‖ = 1 := by convert unit_three h₃ (-15) using 2; norm_num
  rw [norm_mul, h, one_mul]

omit [IsUltrametricDist K] in
lemma small_mul {z w : K} {r : ℝ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < r) :
    ‖z * w‖ < r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt hw

omit [IsUltrametricDist K] in
lemma mul_small {z w : K} {r : ℝ} (hz : ‖z‖ < r) (hw : ‖w‖ ≤ 1) :
    ‖z * w‖ < r := by rw [mul_comm]; exact small_mul hw hz

lemma pow_sub_lt {z w : K} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hd : ‖z - w‖ < 1) (n : ℕ) : ‖z^n - w^n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := add_lt (small_mul hz ih) (mul_small hd (by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw (n := n) : ‖w^n‖ ≤ 1))
    rw [show z ^ (n + 1) - w ^ (n + 1) = z * (z^n - w^n) + (z-w)*w^n by ring]
    exact h

/-- Three equations modulo the maximal ideal are incompatible at E a unit. -/
theorem unit_initial (h₃ : ‖(3 : K)‖ < 1) {E Y : K} (he : ‖E‖ = 1) (hy : ‖Y‖ ≤ 1)
    (ha : ‖-44 * Y + 2 * E^2‖ < 1) (hb : ‖Y^2 + 2 * E^2‖ < 1)
    (hc : ‖Y^5 + E^2 + E^7 + 2 * E^9 + 2 * E^10‖ < 1) : False := by
  have he2 : ‖E^2‖ = 1 := by rw [norm_pow, he, one_pow]
  have h3e : ‖3 * E^2‖ < 1 := mul_small h₃ he2.le
  have hye : ‖Y - E^2‖ < 1 := by
    have h45 : ‖(45 : K) * Y‖ < 1 := by
      rw [show (45:K) = 3 * (↑(15:ℕ) : K) by norm_num]
      exact mul_small (mul_small h₃ (norm_natCast_le_one K 15)) hy
    rw [show Y - E^2 = (-44 * Y + 2 * E^2) + 45 * Y - 3 * E^2 by ring]
    exact sub_lt (add_lt ha h45) h3e
  have he1 : ‖E^2 - 1‖ < 1 := by
    have h := sub_lt (sub_lt hb h3e) (pow_sub_lt hy he2.le hye 2)
    rw [show Y^2 + 2 * E^2 - 3 * E^2 - (Y^2 - (E^2)^2) = E^2 * (E^2 - 1) by ring,
      norm_mul, he2, one_mul] at h
    exact h
  have hy1 : ‖Y - 1‖ < 1 := by
    rw [show Y-1 = (Y-E^2) + (E^2-1) by ring]
    exact add_lt hye he1
  have hi : ‖(1 : K)‖ ≤ 1 := by simp
  have hy5 := pow_sub_lt hy hi hy1 5
  rw [one_pow] at hy5
  have he7 := mul_small (pow_sub_lt he2.le hi he1 3) he.le
  have he9 := mul_small (pow_sub_lt he2.le hi he1 4) he.le
  have he10 := pow_sub_lt he2.le hi he1 5
  have h2 : ‖(2:K)‖ ≤ 1 := (Leading.norm_two h₃).le
  have all := add_lt (add_lt (add_lt (add_lt hy5 he1) he7) (small_mul h2 he9))
    (small_mul h2 he10)
  have h := sub_lt (sub_lt (sub_lt hc all) (mul_small h₃ he.le)) h₃
  have eq : Y ^ 5 + E ^ 2 + E ^ 7 + 2 * E ^ 9 + 2 * E ^ 10 -
      (Y ^ 5 - 1 + (E ^ 2 - 1) + ((E ^ 2) ^ 3 - 1 ^ 3) * E +
      2 * (((E ^ 2) ^ 4 - 1 ^ 4) * E) + 2 * ((E ^ 2) ^ 5 - 1 ^ 5)) - 3 * E - 3 = 1 := by ring
  rw [eq, norm_one] at h
  exact lt_irrefl _ h

lemma natmul_lt {a : K} {m : ℝ} (n : ℕ) (h : ‖a‖ < m) : ‖(n : K) * a‖ < m :=
  small_mul (norm_natCast_le_one K n) h

omit [IsUltrametricDist K] in
lemma half {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : r^2 ≤ s^6) :
    r ≤ s^3 := by
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (pow_nonneg hs.le _)
  rwa [←pow_mul, show 3*2 = 6 by decide]

end Turns.Reversal.Shared.Ux
