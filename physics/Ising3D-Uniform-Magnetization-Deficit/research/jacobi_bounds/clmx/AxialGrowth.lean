import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring

/-!
A single doubling ratio determines the logarithmic decay exponent of an
eventually positive, nonincreasing axial correlation. The conclusion holds
over all integer radii and does not require a limiting power-law amplitude.
-/

open Filter Real
open scoped Topology

namespace Ising3D

/-- A doubling ratio on the integers suffices to identify the axial spin exponent. -/
theorem axial_log_exponent_of_doubling {g : ℕ → ℝ} {Δ : ℝ}
    (hanti : Antitone g) (hpos : ∀ᶠ n in atTop, 0 < g n)
    (hratio : Tendsto (fun n => g (2 * n) / g n) atTop (𝓝 ((2 : ℝ) ^ (-2 * Δ)))) :
    Tendsto (fun R : ℕ => log (g R) / log R) atTop (𝓝 (-2 * Δ)) := by
  have hg (n : ℕ) : 0 < g n := by
    obtain ⟨m, hm, hnm⟩ := (hpos.and (eventually_ge_atTop n)).exists
    exact hm.trans_le (hanti hnm)
  -- The increments of the dyadic log correlations converge.
  let f (k : ℕ) := log (g (2 ^ k))
  have hinc : Tendsto (fun k => f (k + 1) - f k) atTop (𝓝 (-2 * Δ * log 2)) := by
    have h := (hratio.comp (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)).log
      (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
    rw [log_rpow (by norm_num : (0 : ℝ) < 2)] at h
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, f, pow_succ', log_div (hg _).ne' (hg _).ne']
  -- Their Cesàro means telescope. Shifting the numerator one step has the same limit.
  have hrate : Tendsto (fun k => f k / k) atTop (𝓝 (-2 * Δ * log 2)) := by
    have h := hinc.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (f 0))
    rw [add_zero] at h
    refine h.congr fun k => ?_
    rw [Finset.sum_range_sub f]
    ring
  have hnext : Tendsto (fun k => f (k + 1) / k) atTop (𝓝 (-2 * Δ * log 2)) := by
    have h := hrate.add (hinc.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h
    exact h.congr fun k => by ring
  -- Bracket R between consecutive powers of two and use a common denominator.
  have hlog : Tendsto (fun R : ℕ => logb 2 R) atTop atTop :=
    (tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hfloor (R : ℕ) : ⌊logb 2 R⌋₊ = Nat.log 2 R := by
    simpa using natFloor_logb_natCast 2 R
  have hk : Tendsto (Nat.log 2) atTop atTop :=
    (tendsto_nat_floor_atTop.comp hlog).congr hfloor
  have hmid : Tendsto (fun R : ℕ => log (g R) / Nat.log 2 R) atTop
      (𝓝 (-2 * Δ * log 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hnext.comp hk) (hrate.comp hk) ?_ ?_
    · exact Eventually.of_forall fun R => div_le_div_of_nonneg_right
        (log_le_log (hg _) (hanti (Nat.lt_pow_succ_log_self Nat.one_lt_two R).le))
        (Nat.cast_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with R hR
      exact div_le_div_of_nonneg_right
        (log_le_log (hg _) (hanti (Nat.pow_log_le_self 2 hR.ne'))) (Nat.cast_nonneg _)
  -- Replacing the integer logarithm by the real logarithm changes the scale by log 2.
  have hscale : Tendsto (fun R : ℕ => (Nat.log 2 R : ℝ) / logb 2 R) atTop (𝓝 1) := by
    exact (tendsto_nat_floor_div_atTop.comp hlog).congr fun R => by
      simp only [Function.comp_apply, hfloor]
  have h₂ : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have h := (hmid.mul hscale).div_const (log 2)
  rw [mul_one, mul_div_cancel_right₀ _ h₂] at h
  refine h.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0] with R hR
  rw [div_mul_div_cancel₀ (Nat.cast_pos.mpr hR).ne', logb, div_div, div_mul_cancel₀ _ h₂]

/-- The real-radius ratio with integer floors at scale two restricts to integer doubling. -/
theorem axial_log_exponent_of_floor_ratio {g : ℕ → ℝ} {Δ : ℝ}
    (hanti : Antitone g) (hpos : ∀ᶠ n in atTop, 0 < g n)
    (hratio : Tendsto (fun R : ℝ => g ⌊2 * R⌋₊ / g ⌊R⌋₊) atTop (𝓝 ((2 : ℝ) ^ (-2 * Δ)))) :
    Tendsto (fun R : ℕ => log (g R) / log R) atTop (𝓝 (-2 * Δ)) := by
  apply axial_log_exponent_of_doubling hanti hpos
  refine (hratio.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  have he : (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) := by push_cast; rfl
  simp only [Function.comp_apply, he, Nat.floor_natCast]

end Ising3D

#print axioms Ising3D.axial_log_exponent_of_doubling
#print axioms Ising3D.axial_log_exponent_of_floor_ratio
