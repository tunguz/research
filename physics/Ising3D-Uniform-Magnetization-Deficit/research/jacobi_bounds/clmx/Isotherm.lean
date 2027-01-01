import AxialGrowth
import FieldTransfer
import NonzeroQFT.BalancedLowerActual
import QFTModel.Ising3D.Definition

/-! Logarithmic powers in the zero-field free state and the homogeneous
critical isotherm, with an explicit infinite-volume interpretation. -/

open Filter Real IsingI.Magnetic QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation boxSusceptibility)
open scoped Topology

namespace Ising3D

/-- The field and thermodynamic limit in the conclusion are specified in
lattice units. Positivity makes the real logarithm unambiguous. -/
def CriticalIsotherm (δ : ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → 0 < homogeneous h ∧
    Tendsto (center h) atTop (𝓝 (homogeneous h)) ∧
    Tendsto (boxMean h) atTop (𝓝 (homogeneous h))) ∧
  Tendsto (fun h : ℝ => log (homogeneous h) / log h) (𝓝[>] 0) (𝓝 δ⁻¹)

/-- Joint conclusion for a *particular* critical state. -/
def Powers (ν : CriticalState) (Δ δ : ℝ) : Prop :=
  1/2 < Δ ∧ Δ < 3/4 ∧ δ = (3-Δ)/Δ ∧ 3 < δ ∧ δ < 5 ∧
  Tendsto (fun n : ℕ => log (axialCorrelation ν n) / log n) atTop (𝓝 (-2*Δ)) ∧
  Tendsto (fun n : ℕ => log (boxSusceptibility ν n) / log n) atTop (𝓝 (3-2*Δ)) ∧
  CriticalIsotherm δ

private theorem positive_mean (ν : CriticalState) (h : ℝ) (hh : 0 < h) : 0 < homogeneous h := by
  have hm : 0 ≤ homogeneous h :=
    (mean_nonneg (fun _ : ↥(ConstructiveQFT.Model.Ising3D.ScalingLimit.box 1) => 1)
      (fun _ => zero_le_one) hh.le).trans (boxMean_le_homogeneous hh.le 1)
  apply lt_of_le_of_ne hm
  intro e
  have bound := field_lower ν hh 1
  rw [← e, sq, mul_zero, mul_zero, sub_zero] at bound
  let v : ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState := ν
  exact (mul_pos hh (v.boxSusceptibility_pos 1)).not_ge bound

/-- A single zero-field dilation limit suffices. -/
theorem powers_of_ratio (ν : CriticalState) {Δ : ℝ} (hlo : 1/2 < Δ) (hhi : Δ < 3/4)
    (hr : Tendsto (fun R : ℝ => axialCorrelation ν ⌊2 * R⌋₊ / axialCorrelation ν ⌊R⌋₊)
      atTop (𝓝 ((2 : ℝ) ^ (-2 * Δ)))) :
    Powers ν Δ ((3-Δ)/Δ) := by
  let v : ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState := ν
  have hp := v.hasEnergyBound.axial_pos v.selectionMMS
  have hg := axial_log_exponent_of_floor_ratio (Δ := Δ) v.axial_antitone
    (Eventually.of_forall hp) hr
  have ha := amplitude_exponent v hg
  have hd : 0 < Δ := by linarith
  refine ⟨hlo, hhi, rfl, (lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith),
    hg, box_exponent_of_amplitude v ha, fun h hh =>
      ⟨positive_mean ν h hh, tendsto_center hh.le, tendsto_boxMean hh.le⟩, ?_⟩
  rw [inv_div]
  exact field_exponent_of_amplitude v (by linarith) ha

theorem critical_coupling_pos : 0 < criticalBeta :=
  ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalBeta_pos

end Ising3D

#print axioms Ising3D.powers_of_ratio
