import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Interpolation of the logarithmic magnetization exponent from integer scales.
The sampled fields need not decrease monotonically.
-/

open Filter Real
open scoped Topology

namespace Ising3D

private theorem log_nat_atTop :
    Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Consecutive scales have asymptotically equal logarithms. -/
private theorem log_succ_div_log :
    Tendsto (fun n : ℕ => log ↑(n + 1) / log n) atTop (𝓝 1) := by
  have h := (tendsto_log_nat_add_one_sub_log.div_atTop log_nat_atTop).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
  simp only [Nat.cast_add, Nat.cast_one, sub_div, div_self hlog.ne', sub_add_cancel]

/-- Select consecutive scales on either side of a small positive field. -/
private theorem field_bracket {H : ℕ → ℝ} (hH : ∀ n, 1 ≤ n → 0 < H n)
    (hlog : Tendsto (fun n => log (H n)) atTop atBot) :
    ∃ k : ℝ → ℕ, Tendsto k (𝓝[>] 0) atTop ∧
      ∀ᶠ h in 𝓝[>] 0, 1 ≤ k h ∧ H (k h + 1) < h ∧ h ≤ H (k h) := by
  have hneg : Tendsto (fun n => -log (H n)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp hlog
  have cross (h : ℝ) (hh : h ∈ Set.Ioo 0 (H 1)) :
      ∃ n, 1 ≤ n ∧ H (n + 1) < h ∧ h ≤ H n := by
    obtain ⟨n, hn, hhi, hlo⟩ := hneg.exists_le_lt_succ (a := 1) (x := -log h)
      (neg_le_neg (log_le_log hh.1 hh.2.le))
    exact ⟨n, hn, (log_lt_log_iff (hH _ (Nat.succ_pos n)) hh.1).mp (neg_lt_neg_iff.mp hlo),
      (log_le_log_iff hh.1 (hH _ hn)).mp (neg_le_neg_iff.mp hhi)⟩
  let k (h : ℝ) := if hh : h ∈ Set.Ioo 0 (H 1) then (cross h hh).choose else 0
  have hk : ∀ᶠ h in 𝓝[>] 0, 1 ≤ k h ∧ H (k h + 1) < h ∧ h ≤ H (k h) := by
    filter_upwards [Ioo_mem_nhdsGT (hH 1 le_rfl)] with h hh
    simpa only [k, dite_eq_left hh] using (cross h hh).choose_spec
  refine ⟨k, tendsto_atTop.2 ?_, hk⟩
  -- Once h is below H (N + 1), the bracket cannot have index N.
  intro N
  induction N with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ N ih =>
    filter_upwards [ih, hk, Ioo_mem_nhdsGT (hH (N + 1) (Nat.succ_pos N))] with h hn hc hh
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hn (fun heq => by
      rw [heq] at hh
      exact (not_lt_of_ge hc.2.1.le) hh.2))

/-- On each bracket, divide both endpoint values by the same logarithm. -/
private theorem bracket_limit {k : ℝ → ℕ} (hk : Tendsto k (𝓝[>] 0) atTop)
    {u : ℕ → ℝ} {v : ℝ → ℝ} {c : ℝ}
    (hu : Tendsto (fun n => u n / log n) atTop (𝓝 c))
    (hv : ∀ᶠ h in 𝓝[>] 0, u (k h + 1) ≤ v h ∧ v h ≤ u (k h)) :
    Tendsto (fun h => v h / log (k h)) (𝓝[>] 0) (𝓝 c) := by
  have hsucc : Tendsto (fun n : ℕ => u (n + 1) / log n) atTop (𝓝 c) := by
    have h := (hu.comp (tendsto_add_atTop_nat 1)).mul log_succ_div_log
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_div_cancel₀ (log_pos (by exact_mod_cast Nat.succ_lt_succ hn)).ne'
  have hpos := (log_nat_atTop.comp hk).eventually (eventually_ge_atTop 0)
  exact (hsucc.comp hk).squeeze' (hu.comp hk)
    ((hv.and hpos).mono fun _ h => div_le_div_of_nonneg_right h.1.1 h.2)
    ((hv.and hpos).mono fun _ h => div_le_div_of_nonneg_right h.1.2 h.2)

/-- Logarithmic rates for the field and magnetization along integer scales
determine the full right-hand critical isotherm exponent. -/
theorem field_limit_of_log_scales
    {m : ℝ → ℝ} {H : ℕ → ℝ} {a b : ℝ}
    (hm : MonotoneOn m (Set.Ici 0))
    (hH : ∀ n, 1 ≤ n → 0 < H n) (hmH : ∀ n, 1 ≤ n → 0 < m (H n))
    (ha : 0 < a)
    (hscale : Tendsto (fun n => log (H n) / log n) atTop (𝓝 (-a)))
    (hmag : Tendsto (fun n => log (m (H n)) / log n) atTop (𝓝 (-b))) :
    Tendsto (fun h : ℝ => log (m h) / log h) (𝓝[>] 0) (𝓝 (b / a)) := by
  have hlog : Tendsto (fun n => log (H n)) atTop atBot := by
    refine (hscale.neg_mul_atTop (neg_lt_zero.mpr ha) log_nat_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_mul_cancel₀ _ (log_pos (by exact_mod_cast hn)).ne'
  obtain ⟨k, hk, hc⟩ := field_bracket hH hlog
  have hden : Tendsto (fun h => log h / log (k h)) (𝓝[>] 0) (𝓝 (-a)) := by
    refine bracket_limit hk hscale ?_
    filter_upwards [hc] with h ⟨_, hlo, hhi⟩
    have hp := hH _ (Nat.succ_pos (k h))
    exact ⟨log_le_log hp hlo.le, log_le_log (hp.trans hlo) hhi⟩
  have hnum : Tendsto (fun h => log (m h) / log (k h)) (𝓝[>] 0) (𝓝 (-b)) := by
    refine bracket_limit hk hmag ?_
    filter_upwards [hc] with h ⟨hn, hlo, hhi⟩
    have hp := hH _ (Nat.succ_pos (k h))
    have hh := hp.trans hlo
    have hmlo := hm hp.le hh.le hlo.le
    have hmpos := hmH _ (Nat.succ_pos (k h))
    exact ⟨log_le_log hmpos hmlo,
      log_le_log (hmpos.trans_le hmlo) (hm hh.le (hH _ hn).le hhi)⟩
  have h := hnum.div hden (neg_ne_zero.mpr ha.ne')
  rw [neg_div_neg_eq] at h
  refine h.congr' ?_
  filter_upwards [(log_nat_atTop.comp hk).eventually (eventually_gt_atTop 0)] with x hx
  exact div_div_div_cancel_right₀ hx.ne' _ _

end Ising3D

#print axioms Ising3D.field_limit_of_log_scales
