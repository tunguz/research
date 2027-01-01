import IsingI.Bubble
import IsingI.Magnetic

/-!
At the susceptibility field the square-bubble bound makes the loss in
the homogeneous response uniform. MMS converts the axial factor in this
response to the susceptibility amplitude.
-/

open ConstructiveQFT.Model.Ising3D.ScalingLimit IsingI.Magnetic

namespace Ising3D

private theorem sqrt_axial_le_amplitude (ν : CriticalState) (R : ℕ) (hR : 0 < R) :
    Real.sqrt (axialCorrelation ν R) ≤ Real.sqrt 27 * amplitude ν R := by
  rw [amplitude, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 27)]
  apply Real.sqrt_le_sqrt
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact ν.selectionMMS.axial_cube_le R hR

/-- The axial and susceptibility amplitudes are comparable at every positive radius. -/
theorem amplitude_comparable (ν : CriticalState) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℕ, 0 < R →
      c * Real.sqrt (axialCorrelation ν R) ≤ amplitude ν R ∧
      amplitude ν R ≤ C * Real.sqrt (axialCorrelation ν R) := by
  obtain ⟨C, hC, h⟩ := exists_amplitude_le ν
  refine ⟨(Real.sqrt 27)⁻¹, C, by positivity, hC, fun R hR => ⟨?_, h R hR⟩⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact sqrt_axial_le_amplitude ν R hR

/-- Uniform upper bound for the free infinite-volume response at the reference field. -/
theorem homogeneous_baseField_upper (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R →
      homogeneous (baseField ν R) ≤ C * amplitude ν R := by
  obtain ⟨K, hK, hresp⟩ := homogeneous_response ν
  obtain ⟨_, B, _, hB, hbubble⟩ := IsingI.square_bubble ν
  refine ⟨K * Real.sqrt 27 * (B ^ ((3 : ℝ)⁻¹) + 1), by positivity, fun R hR => ?_⟩
  have hloss : loss ν R ≤ B := by
    rw [loss, div_le_iff₀ (IsingI.Record.mass_pos ν hR), IsingI.Record.mass, ← mul_div_assoc]
    exact (hbubble R hR).2
  have h := hresp R hR 1 zero_lt_one
  simp only [one_mul, Real.one_rpow, mul_one] at h
  calc
    _ ≤ K * Real.sqrt (axialCorrelation ν R) * (loss ν R ^ ((3 : ℝ)⁻¹) + 1) := h
    _ ≤ K * (Real.sqrt 27 * amplitude ν R) * (B ^ ((3 : ℝ)⁻¹) + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_axial_le_amplitude ν R hR) hK.le)
        (add_le_add_left (Real.rpow_le_rpow (loss_pos ν hR).le hloss (by positivity)) _)
        (by have := loss_pos ν hR; positivity) (by have := amplitude_pos ν hR; positivity)
    _ = _ := by ring

end Ising3D

#print axioms Ising3D.amplitude_comparable
#print axioms Ising3D.homogeneous_baseField_upper
