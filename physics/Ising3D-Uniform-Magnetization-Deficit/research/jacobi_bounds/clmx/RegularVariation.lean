import MagneticExponent
import RVCalibration

/-!
Regular variation of the homogeneous magnetization at the critical
coupling of the nearest-neighbor simple cubic Ising model. Both statements
are closed. The scaling dimension, law and positive calibration constant
are obtained in the proof.
-/

open Filter Real IsingI.Magnetic
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

namespace Ising3D

/-- The dimension of the zero-field scaling limit controls the response
to every fixed positive dilation of the applied field. -/
theorem magnetic_regular_variation :
    0 < criticalBeta ∧
    ∃ (ν : CriticalState) (Δ δ : ℝ), Powers ν Δ δ ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun h : ℝ => homogeneous (t * h) / homogeneous h)
        (𝓝[>] 0) (𝓝 (t ^ (δ⁻¹)))) ∧
      ∃ (p : NormalizationTest) (μ : FieldLaw), IsFullScalingLimit ν p μ ∧
        HasScalingExponent ν p Δ ∧ IsScaleCovariant μ Δ ∧
        ∃ M : ℝ, 0 < M ∧ Tendsto (rvResponse (rvProbe ν p)) atTop (𝓝 M) := by
  obtain ⟨hβ, ν, Δ, δ, hp, p, μ, hl, hΔ, hs⟩ := magnetic_exponent
  have hd : 0 < Δ := lt_trans (by norm_num) hp.1
  have h3 : Δ < 3 := lt_trans hp.2.1 (by norm_num)
  refine ⟨hβ, ν, Δ, δ, hp, ?_, p, μ, hl, hΔ, hs, rv_calibration (ν := ν) hl hΔ hd⟩
  rw [hp.2.2.1, inv_div]
  exact rv_of_full (ν := ν) hl hΔ hd h3

/-- At each positive field, first take the limit of free cubes. As the
field decreases to zero, the resulting positive mean varies regularly. -/
theorem critical_isotherm_regular_variation :
    ∃ δ : ℝ, 3 < δ ∧ δ < 5 ∧
      (∀ h : ℝ, 0 < h → 0 < homogeneous h ∧
        Tendsto (center h) atTop (𝓝 (homogeneous h)) ∧
        Tendsto (boxMean h) atTop (𝓝 (homogeneous h))) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun h : ℝ => homogeneous (t * h) / homogeneous h)
        (𝓝[>] 0) (𝓝 (t ^ (δ⁻¹)))) ∧
      Tendsto (fun h : ℝ => log (homogeneous h) / log h) (𝓝[>] 0) (𝓝 δ⁻¹) := by
  obtain ⟨_, _, _, δ, ⟨_, _, _, lo, hi, _, _, hfield, hlog⟩, hratio, _⟩ :=
    magnetic_regular_variation
  exact ⟨δ, lo, hi, hfield, hratio, hlog⟩

end Ising3D

#print axioms Ising3D.magnetic_regular_variation
#print axioms Ising3D.critical_isotherm_regular_variation
