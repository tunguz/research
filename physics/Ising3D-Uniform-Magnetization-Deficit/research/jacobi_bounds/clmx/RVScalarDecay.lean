import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Tactic.Linarith

/-! Decay of the reciprocal volume times spin scale, without monotonicity. -/

open Filter Real
open scoped Topology

namespace Ising3D

/-- A uniformly contracting step to a smaller index forces growth on the tail.
First propagate a finite positive lower bound, then amplify it arbitrarily. -/
private theorem grows_of_contraction {v : ℕ → ℝ} {f : ℕ → ℕ}
    (hp : ∀ᶠ n in atTop, 0 < v n) (hf : Tendsto f atTop atTop)
    (hlt : ∀ᶠ n in atTop, f n < n) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (h : ∀ᶠ n in atTop, v (f n) ≤ q * v n) : Tendsto v atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((hf.eventually_ge_atTop N).and (hlt.and h))
  obtain ⟨j, hj, hm⟩ := Finset.exists_min_image (Finset.Icc N (N + L)) v
    (Finset.nonempty_Icc.mpr (Nat.le_add_right _ _))
  have hjp := hN j (Finset.mem_Icc.mp hj).1
  have hb : ∀ᶠ n in atTop, v j ≤ v n := by
    refine eventually_atTop.mpr ⟨N, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hl : n ≤ N + L
      · exact hm _ (Finset.mem_Icc.mpr ⟨hn, hl⟩)
      obtain ⟨hnf, hfn, hcn⟩ := hL n (by omega)
      exact (ih (f n) hfn hnf).trans (hcn.trans (mul_le_of_le_one_left (hN n hn).le hq'.le))
  have boost (k : ℕ) (M : ℝ) (hk : q ^ k * M ≤ v j) : ∀ᶠ n in atTop, M ≤ v n := by
    induction k generalizing M with
    | zero =>
      simp only [pow_zero, one_mul] at hk
      exact hb.mono fun _ hn => hk.trans hn
    | succ k ih =>
      rw [pow_succ, mul_assoc] at hk
      filter_upwards [hf.eventually (ih _ hk), h] with n hn hcn
      exact (mul_le_mul_iff_right₀ hq).mp (hn.trans hcn)
  refine tendsto_atTop.mpr fun M => ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const M
  rw [zero_mul] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hjp).exists
  exact boost k M hk.le

/-- For a spin scale regularly varying with index -d, d < 3, the corresponding
field tends to zero. Only the ratio at dilation 1/2 is needed. -/
theorem rv_sample_zero {u : ℕ → ℝ} {d : ℝ} (hd3 : d < 3)
    (hp : ∀ᶠ n in atTop, 0 < u n)
    (hu : ∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ => u ⌊r * (n : ℝ)⌋₊ / u n)
      atTop (𝓝 (r ^ (-d)))) :
    Tendsto (fun n : ℕ => ((n : ℝ)^3 * u n)⁻¹) atTop (𝓝 0) := by
  let v (n : ℕ) := (n : ℝ)^3 * u n
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  let f (n : ℕ) := ⌊r * (n : ℝ)⌋₊
  have hat : Tendsto (fun n : ℕ => r * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop atTop := tendsto_nat_floor_atTop.comp hat
  have hpos : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [hp, eventually_gt_atTop 0] with n hn hn'
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hn') _) hn
  have hflt : ∀ᶠ n in atTop, f n < n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (Nat.floor_lt (mul_pos hr hn').le).mpr (mul_lt_of_lt_one_left hn' hr')
  have hfloor : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 r) := by
    have h := (tendsto_nat_floor_div_atTop.comp hat).mul_const r
    rw [one_mul] at h
    refine h.congr fun n => ?_
    change (f n : ℝ) / (r * n) * r = _
    rw [div_mul_eq_mul_div, mul_comm r, mul_div_mul_right _ _ hr.ne']
  have hratio : Tendsto (fun n => v (f n) / v n) atTop (𝓝 (r ^ (3 - d))) := by
    have h := (hfloor.pow 3).mul (hu r hr)
    have hc : r ^ (3 : ℕ) * r ^ (-d) = r ^ (3 - d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr, sub_eq_add_neg]
      norm_num
    rw [hc] at h
    exact h.congr fun n => by rw [div_pow, div_mul_div_comm]
  obtain ⟨q, hq, hq'⟩ := exists_between (Real.rpow_lt_one hr.le hr' (sub_pos.mpr hd3))
  have hpq := (Real.rpow_pos_of_pos hr _).trans hq
  have h : ∀ᶠ n in atTop, v (f n) ≤ q * v n := by
    filter_upwards [hpos, hratio.eventually_lt_const hq] with n hn hc
    exact ((div_lt_iff₀ hn).mp hc).le
  exact (grows_of_contraction hpos hf hflt hpq hq' h).inv_tendsto_atTop

end Ising3D

#print axioms Ising3D.rv_sample_zero
