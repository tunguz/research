import FieldLower
import FieldUpper
import FieldLimit
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonGaussianQFT.Fourier.Energy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! A logarithmic axial power implies the critical isotherm power for the
actual CLMX field. No information on the leading amplitude is used. -/

open ConstructiveQFT.Model.Ising3D.ScalingLimit IsingI.Magnetic Filter Real
open scoped Topology

namespace Ising3D

private theorem log_comparable {f g : ℕ → ℝ} {a c C : ℝ}
    (hf : ∀ n : ℕ, 0 < n → 0 < f n) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → c * f n ≤ g n ∧ g n ≤ C * f n)
    (hlim : Tendsto (fun n : ℕ => log (f n) / log n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => log (g n) / log n) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have add (x : ℝ) : Tendsto (fun n : ℕ => log x / log n + log (f n) / log n)
      atTop (𝓝 a) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := log x)).div_atTop ht).add hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (add c) (add C) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : 0 < n := by omega
    rw [← add_div, ← log_mul hc.ne' (hf n hn').ne']
    exact div_le_div_of_nonneg_right (log_le_log (mul_pos hc (hf n hn')) (h n hn').1)
      (log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : 0 < n := by omega
    rw [← add_div, ← log_mul hC.ne' (hf n hn').ne']
    exact div_le_div_of_nonneg_right
      (log_le_log ((mul_pos hc (hf n hn')).trans_le (h n hn').1) (h n hn').2)
      (log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le

theorem amplitude_exponent (ν : CriticalState) {Δ : ℝ}
    (hg : Tendsto (fun n : ℕ => log (axialCorrelation ν n) / log n)
      atTop (𝓝 (-2 * Δ))) :
    Tendsto (fun n : ℕ => log (amplitude ν n) / log n) atTop (𝓝 (-Δ)) := by
  obtain ⟨c, C, hc, hC, hh⟩ := amplitude_comparable ν
  have hp := ν.hasEnergyBound.axial_pos ν.selectionMMS
  refine log_comparable (fun n _ => Real.sqrt_pos.mpr (hp n)) hc hC hh ?_
  have hi := hg.div_const 2
  rw [show -2 * Δ / 2 = -Δ by ring] at hi
  refine hi.congr fun n => ?_
  rw [log_sqrt (hp n).le]
  ring

/-- The sharp-cube susceptibility is exactly volume scale times squared amplitude. -/
theorem box_exponent_of_amplitude (ν : CriticalState) {Δ : ℝ}
    (ha : Tendsto (fun n : ℕ => log (amplitude ν n) / log n) atTop (𝓝 (-Δ))) :
    Tendsto (fun n : ℕ => log (boxSusceptibility ν n) / log n)
      atTop (𝓝 (3 - 2 * Δ)) := by
  have ht := (ha.const_mul 2).add_const 3
  rw [show 2 * -Δ + 3 = 3 - 2 * Δ by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 0 < n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hlog := log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
  have he := congrArg log (amplitude_sq ν hn')
  rw [log_div (ν.boxSusceptibility_pos n).ne' (by positivity), log_pow, log_pow] at he
  push_cast at he
  change 2 * (log (amplitude ν n) / log n) + 3 = _
  field_simp
  linarith

theorem sample_field_exponent (ν : CriticalState) {Δ : ℝ}
    (ha : Tendsto (fun n : ℕ => log (amplitude ν n) / log n) atTop (𝓝 (-Δ))) :
    Tendsto (fun n : ℕ => log (baseField ν n) / log n) atTop (𝓝 (-(3 - Δ))) := by
  have ht := ha.sub (box_exponent_of_amplitude ν ha)
  rw [show -Δ - (3 - 2 * Δ) = -(3 - Δ) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← baseField_mul_susceptibility ν hn,
      log_mul (baseField_pos ν hn).ne' (ν.boxSusceptibility_pos n).ne', add_div, add_sub_cancel_right]

/-- Transfer to the infinite homogeneous field, through all h decreasing to zero. -/
theorem field_exponent_of_amplitude (ν : CriticalState) {Δ : ℝ} (hd : Δ < 3)
    (ha : Tendsto (fun n : ℕ => log (amplitude ν n) / log n) atTop (𝓝 (-Δ))) :
    Tendsto (fun h : ℝ => log (homogeneous h) / log h)
      (𝓝[>] 0) (𝓝 (Δ / (3 - Δ))) := by
  obtain ⟨C, hC, hu⟩ := homogeneous_baseField_upper ν
  refine field_limit_of_log_scales homogeneous_mono (H := baseField ν)
    (fun _ hn => baseField_pos ν hn)
    (fun n hn => (div_pos (amplitude_pos ν hn) (by norm_num : (0 : ℝ) < 6)).trans_le
      (homogeneous_baseField_lower ν n hn))
    (sub_pos.mpr hd) (sample_field_exponent ν ha) ?_
  apply log_comparable (fun _ hn => amplitude_pos ν hn)
    (by norm_num : (0 : ℝ) < 1 / 6) hC _ ha
  intro n hn
  exact ⟨by simpa only [one_div, inv_mul_eq_div] using homogeneous_baseField_lower ν n hn, hu n hn⟩

end Ising3D

#print axioms Ising3D.field_exponent_of_amplitude
