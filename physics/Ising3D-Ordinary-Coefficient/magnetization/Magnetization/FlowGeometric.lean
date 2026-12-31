import Ising.Shared.Foundations.Prelude

/-!
# Summing overlaps of dyadic flow levels

When the larger scale is `2^k`, summation over the smaller scale costs
at most another factor `2 * 2^k`. The cutoff at separation `d` gives a
uniform inverse-distance estimate.
-/

namespace Magnetization

open Finset

private theorem flow_layer {k m : ℕ} (hm : m ≤ k + 1) {g : ℕ → ℝ}
    (hg : ∀ j ∈ range m, g j ≤ 24 * (2:ℝ)^j / ((2:ℝ)^k)^2) :
    (∑ j ∈ range m, g j) ≤ 48 / (2:ℝ)^k := by
  have hs : (∑ j ∈ range m, (2:ℝ)^j) ≤ (2:ℝ)^k * 2 := by
    rw [← pow_succ]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
    have h := geom_sum_mul (2:ℝ) m
    norm_num at h
    linarith
  calc
    _ ≤ ∑ j ∈ range m, 24 * (2:ℝ)^j / ((2:ℝ)^k)^2 := sum_le_sum hg
    _ = 24 * (∑ j ∈ range m, (2:ℝ)^j) / ((2:ℝ)^k)^2 := by rw [← sum_div, ← mul_sum]
    _ ≤ 24 * ((2:ℝ)^k * 2) / ((2:ℝ)^k)^2 := by gcongr
    _ = _ := by field_simp; ring

/-- The two new edges of the square of indices at level `k` contribute
at most `96 / 2^k`. The majorant below increases by exactly this amount
once the separation permits an overlap. -/
private theorem flow_geom_aux {k : ℕ} {d : ℝ} (hd : 0 ≤ d) {f : ℕ → ℕ → ℝ}
    (hb : ∀ j ∈ range k, ∀ l ∈ range k,
      f j l ≤ 24 * (2:ℝ)^min j l / ((2:ℝ)^max j l)^2)
    (hz : ∀ j ∈ range k, ∀ l ∈ range k, 2 * (2:ℝ)^max j l < d → f j l = 0) :
    (∑ j ∈ range k, ∑ l ∈ range k, f j l) ≤
      max 0 (576 / (1+d) - 192 / (2:ℝ)^k) := by
  induction k with
  | zero => simpa only [range_zero, sum_empty] using
      (le_max_left (0:ℝ) (576 / (1+d) - 192 / (2:ℝ)^0))
  | succ k ih =>
    have inc : ∀ {j}, j ∈ range k → j ∈ range (k+1) :=
      fun hj => mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj))
    have hk : k ∈ range (k+1) := mem_range.mpr (Nat.lt_succ_self _)
    have prev := ih (fun j hj l hl => hb j (inc hj) l (inc hl))
      (fun j hj l hl => hz j (inc hj) l (inc hl))
    rw [sum_range_succ]
    simp_rw [show ∀ j, (∑ l ∈ range (k+1), f j l) =
      (∑ l ∈ range k, f j l) + f j k from fun _ => sum_range_succ _ _]
    rw [sum_add_distrib, ← sum_range_succ]
    by_cases hfar : 2 * (2:ℝ)^k < d
    · have hcol : (∑ j ∈ range k, f j k) = 0 := by
        refine sum_eq_zero fun j hj => hz j (inc hj) k hk ?_
        rwa [max_eq_right (mem_range.mp hj).le]
      have hrow : (∑ l ∈ range (k+1), f k l) = 0 := by
        refine sum_eq_zero fun l hl => hz k hk l hl ?_
        rwa [max_eq_left (Nat.le_of_lt_succ (mem_range.mp hl))]
      rw [hcol, hrow, add_zero, add_zero]
      refine prev.trans (max_le_max le_rfl (sub_le_sub_left ?_ _))
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
    · have hcol : (∑ j ∈ range k, f j k) ≤ 48 / (2:ℝ)^k := by
        refine flow_layer (Nat.le_succ _) fun j hj => ?_
        have hjk := (mem_range.mp hj).le
        simpa only [min_eq_left hjk, max_eq_right hjk] using hb j (inc hj) k hk
      have hrow : (∑ l ∈ range (k+1), f k l) ≤ 48 / (2:ℝ)^k := by
        refine flow_layer le_rfl fun l hl => ?_
        have hlk := Nat.le_of_lt_succ (mem_range.mp hl)
        simpa only [min_eq_right hlk, max_eq_left hlk] using hb k hk l hl
      have hpos : 192 / (2:ℝ)^k ≤ 576 / (1+d) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
      rw [max_eq_right (sub_nonneg.mpr hpos)] at prev
      refine (add_le_add (add_le_add prev hcol) hrow).trans (le_max_of_le_right ?_)
      rw [pow_succ]
      apply le_of_eq
      ring

/-- Inverse-distance bound for dyadic flow overlaps, uniform in the
number of dyadic levels. The entries need not be nonnegative. -/
theorem flow_geom {k : ℕ} {d : ℝ} (hd : 0 ≤ d) {f : ℕ → ℕ → ℝ}
    (hb : ∀ j ∈ range k, ∀ l ∈ range k,
      f j l ≤ 24 * (2:ℝ)^min j l / ((2:ℝ)^max j l)^2)
    (hz : ∀ j ∈ range k, ∀ l ∈ range k, 2 * (2:ℝ)^max j l < d → f j l = 0) :
    (∑ j ∈ range k, ∑ l ∈ range k, f j l) ≤ 10000 / (1+d) := by
  refine (flow_geom_aux hd hb hz).trans (max_le (by positivity) ?_)
  exact (sub_le_self _ (by positivity)).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end Magnetization
