import UniqueCFT.Comparator.Unique
import UniqueCFT.Model.Reconstruction
import UniqueCFT.Model.Uniqueness
import UniqueCFT.Lattice.TwoPoint.Full
import Isotherm

/-!
The CLMX comparator theorem and the positive-field critical isotherm.
Here Δ is a scaling exponent of the full variance-normalized limit.
Only the zero-field axial ratio at dilation 2 enters the lattice transfer.
-/

open Filter Real IsingI.Magnetic
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
open scoped Topology

namespace Ising3D

/-- The critical free state exists. The same exponent controls the
two-point function, box susceptibility and homogeneous magnetization. -/
theorem magnetic_exponent :
    0 < criticalBeta ∧
    ∃ (ν : CriticalState) (Δ δ : ℝ), Powers ν Δ δ ∧
      ∃ (p : NormalizationTest) (μ : FieldLaw), IsFullScalingLimit ν p μ ∧
        HasScalingExponent ν p Δ ∧ IsScaleCovariant μ Δ := by
  obtain ⟨ν⟩ := UniqueCFT.critical_state_nonempty
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  have lim : UniqueCFT.HasUniqueCFTLimit ν := exists_unique_cft_limit ν
  obtain ⟨μ, hl⟩ := (UniqueCFT.unique_cft_iff_full ν p).mp lim
  obtain ⟨Δ, hlo, hhi, hΔ, hscale, _, _⟩ :=
    UniqueCFT.TwoPoint.full_spin_asymptotics ν p μ hl
  exact ⟨critical_coupling_pos, ν, Δ, (3-Δ)/Δ, powers_of_ratio ν hlo hhi
      (UniqueCFT.TwoPoint.full_axial_ratio_atTop (ν := ν) hl hΔ (s := 2) (by norm_num)),
    p, μ, hl, hΔ, hscale⟩

/-- Statement entirely in the vocabulary of the homogeneous Ising field. -/
theorem critical_isotherm_exponent :
    ∃ δ : ℝ, 3 < δ ∧ δ < 5 ∧
      (∀ h : ℝ, 0 < h → 0 < homogeneous h ∧
        Tendsto (center h) atTop (𝓝 (homogeneous h)) ∧
        Tendsto (boxMean h) atTop (𝓝 (homogeneous h))) ∧
      Tendsto (fun h : ℝ => log (homogeneous h) / log h) (𝓝[>] 0) (𝓝 δ⁻¹) := by
  obtain ⟨_, _, _, δ, ⟨_, _, _, lo, hi, _, _, field⟩, _⟩ := magnetic_exponent
  exact ⟨δ, lo, hi, field⟩

end Ising3D

#print axioms Ising3D.magnetic_exponent
#print axioms Ising3D.critical_isotherm_exponent
