import FieldLower
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonGaussianQFT.Fourier.Energy
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.BalancedLowerActual
import RVNorm

/-! Nonvanishing at field scales built from the CLMX probe. A bounded
ratio to the axial unit controls the cost of changing both the strength
of the applied field and the normalization of the observed spin. -/

open Filter IsingI.Magnetic
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology

namespace Ising3D

/-- If the response is smaller than the probe unit, the covariance
subtraction is bounded by a constant times volume times unit times response. -/
private theorem axial_le_response (ν : CriticalState) (n : ℕ) (hn : 0 < n)
    {u : ℝ} (hu : 0 < u) (hle : homogeneous (((n : ℝ)^3 * u)⁻¹) ≤ u) :
    rvUnit ν n ^ 2 ≤ 756 * u * homogeneous (((n : ℝ)^3 * u)⁻¹) := by
  let h := ((n : ℝ)^3 * u)⁻¹
  have hh : 0 < h := by unfold h; positivity
  have hm : 0 ≤ homogeneous h :=
    (mean_nonneg (fun _ : ↥(box n) => 1) (fun _ => zero_le_one) hh.le).trans
      (boxMean_le_homogeneous hh.le n)
  have hc : ((box n).card : ℝ) ≤ 27 * (n : ℝ)^3 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [box_card_cast]
    calc
      _ ≤ (3 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have hcost : ((box n).card : ℝ) * homogeneous h ^ 2 ≤
      27 * (n : ℝ)^3 * (u * homogeneous h) := by
    apply mul_le_mul hc _ (sq_nonneg _) (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle hm
  have hl := field_lower ν hh n
  rw [show h = ((n : ℝ)^3 * u)⁻¹ from rfl, inv_mul_le_iff₀ (by positivity)] at hl
  change Real.sqrt (axialCorrelation ν n) ^ 2 ≤ 756 * u * homogeneous h
  rw [Real.sq_sqrt (ν.hasEnergyBound.axial_pos ν.selectionMMS n).le]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ)^3)
  linarith only [hcost, ν.selectionMMS.axial_cube_le n hn, hl]

theorem rv_norm_pos (ν : CriticalState) {u : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hu : Tendsto (fun n => u n / rvUnit ν n) atTop (𝓝 b)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ homogeneous (((n : ℝ)^3 * u n)⁻¹) / u n := by
  refine ⟨min 1 (756 * (b+1)^2)⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hu.eventually_const_lt hb,
    hu.eventually_lt_const (show b < b+1 by linarith)] with n hn hp hq
  have hs := rvUnit_pos ν n
  have hu' : 0 < u n := by simpa using (lt_div_iff₀ hs).mp hp
  have hbound := (div_lt_iff₀ hs).mp hq
  have hsquare := pow_le_pow_left₀ hu'.le hbound.le 2
  rw [mul_pow] at hsquare
  rw [le_div_iff₀ hu']
  rcases le_total (u n) (homogeneous (((n : ℝ)^3 * u n)⁻¹)) with h | h
  · exact (mul_le_of_le_one_left hu'.le (min_le_left _ _)).trans h
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu'.le)
  rw [inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hu'
  have hax := axial_le_response ν n hn hu' h
  linarith only [hsquare, mul_le_mul_of_nonneg_left hax (sq_nonneg (b+1))]

end Ising3D

#print axioms Ising3D.rv_norm_pos
