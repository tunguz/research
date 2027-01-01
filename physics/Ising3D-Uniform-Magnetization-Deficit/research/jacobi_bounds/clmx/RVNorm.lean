import AxialGrowth
import UniqueCFT.Lattice.TwoPoint.Full
import IsingI.Auxiliary
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio

/-!
Converting CLMX test units into axial units along the inverse integer meshes.
The comparison has a positive limit, allowing a slowly varying factor in the
spin correlation.
-/

open Filter Real UniqueCFT.TwoPoint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open scoped Topology

namespace Ising3D

noncomputable def rvUnit (ν : CriticalState) (n : ℕ) : ℝ := Real.sqrt (axialCorrelation ν n)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {Δ : ℝ}

theorem rvUnit_pos (ν : CriticalState) (n : ℕ) : 0 < rvUnit ν n := by
  let v : ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState := ν
  exact sqrt_pos.mpr (v.hasEnergyBound.axial_pos v.selectionMMS n)

theorem rvUnit_ratio (hl : IsFullScalingLimit ν p μ) (hΔ : HasScalingExponent ν p Δ)
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => rvUnit ν ⌊r * (n : ℝ)⌋₊ / rvUnit ν n)
      atTop (𝓝 (r ^ (-Δ))) := by
  refine ((full_sqrt_axial_ratio_atTop (ν := ν) hl hΔ hr).comp
    tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.floor_natCast, rvUnit]

theorem rv_mesh :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

theorem rvUnit_probe (hl : IsFullScalingLimit ν p μ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => normalization ν p (n : ℝ)⁻¹ / rvUnit ν n)
      atTop (𝓝 c) := by
  obtain ⟨a, _, ha, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hμ := hl.isSubsequentialScalingLimit (a := a) ⟨ha, hz⟩
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ hμ
  refine ⟨_, inv_pos.mpr (sqrt_pos.mpr (radial_pos (ν := ν) hμ hK zero_lt_one)), ?_⟩
  refine ((full_probe_over_axial (ν := ν) hl hK).comp rv_mesh).congr fun n => ?_
  simp only [Function.comp_apply, one_div, inv_inv, Nat.floor_natCast, rvUnit]

end Ising3D

#print axioms Ising3D.rvUnit_pos
#print axioms Ising3D.rvUnit_ratio
#print axioms Ising3D.rvUnit_probe
