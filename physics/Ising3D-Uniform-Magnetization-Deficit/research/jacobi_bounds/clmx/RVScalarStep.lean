import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed

/-! Successive field scales are asymptotically equal by monotonicity
of the response and asymptotics of the field times its response. -/

open Filter
open scoped Topology

namespace Ising3D

private theorem scalar_ratio_bounds {m : ℝ → ℝ} (hm : MonotoneOn m (Set.Ici 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hmb : 0 < m b) :
    min 1 (a * m a / (b * m b)) ≤ a/b ∧ a/b ≤ max 1 (a * m a / (b * m b)) := by
  rw [← div_mul_div_comm]
  have hp := (div_pos ha hb).le
  rcases le_total a b with h | h
  · have hle := (div_le_one hmb).mpr (hm ha.le hb.le h)
    exact ⟨min_le_of_right_le (mul_le_of_le_one_right hp hle),
      le_max_of_le_left ((div_le_one hb).mpr h)⟩
  · have hle := (one_le_div hmb).mpr (hm hb.le ha.le h)
    exact ⟨min_le_of_left_le ((one_le_div hb).mpr h),
      le_max_of_le_right (le_mul_of_one_le_right hp hle)⟩

/-- The asymptotic response at the sample fields controls their relative spacing.
In particular the field sequence itself need not be monotone. -/
theorem rv_sample_step {m : ℝ → ℝ} {u : ℕ → ℝ} {C : ℝ}
    (hc : 0 < C) (hp : ∀ᶠ n in atTop, 0 < u n)
    (hs : Tendsto (fun n : ℕ => m (((n : ℝ)^3 * u n)⁻¹) / u n) atTop (𝓝 C))
    (hm : MonotoneOn m (Set.Ici 0)) :
    Tendsto (fun n : ℕ => ((↑(n+1) : ℝ)^3 * u (n+1))⁻¹ / ((n:ℝ)^3 * u n)⁻¹)
      atTop (𝓝 1) := by
  let H (n : ℕ) := ((n:ℝ)^3 * u n)⁻¹
  let D (n : ℕ) := (H (n+1) * m (H (n+1))) / (H n * m (H n))
  have hd : Tendsto D atTop (𝓝 1) := by
    have h := (((hs.comp (tendsto_add_atTop_nat 1)).div hs hc.ne').mul
      ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow 3))
    rw [div_self hc.ne', one_pow, one_mul] at h
    refine h.congr fun n => ?_
    simp only [Pi.div_apply, Function.comp_apply, div_pow]
    simp only [D, H, Nat.cast_add, Nat.cast_one, div_eq_mul_inv,
      mul_inv_rev, inv_inv, mul_comm, mul_left_comm, mul_assoc]
  have hpos : ∀ᶠ n in atTop, 0 < H n := by
    filter_upwards [hp, eventually_gt_atTop 0] with n h hn
    exact inv_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) h)
  have hb : ∀ᶠ n in atTop, min 1 (D n) ≤ H (n+1) / H n ∧ H (n+1) / H n ≤ max 1 (D n) := by
    filter_upwards [hpos, (tendsto_add_atTop_nat 1).eventually hpos, hp, hs.eventually
      (lt_mem_nhds hc)] with n hn hnext h hlim
    exact scalar_ratio_bounds hm hnext hn (by simpa only [zero_mul] using (lt_div_iff₀ h).mp hlim)
  have hmin := (tendsto_const_nhds (x := (1 : ℝ))).min hd
  have hmax := (tendsto_const_nhds (x := (1 : ℝ))).max hd
  rw [min_self] at hmin
  rw [max_self] at hmax
  exact hmin.squeeze' hmax (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end Ising3D
#print axioms Ising3D.rv_sample_step
