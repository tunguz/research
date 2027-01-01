import MagBulk
import RegularVariation

/-!
# Calibrated field and bulk pressure

The same critical state and normalization test determine the field
sequence and the coefficient in the limiting bulk pressure law.
-/

noncomputable section
namespace Ising3D.Per

open Filter IsingI.Magnetic QFTModel.Ising3D
open scoped Topology

/-- Field normalized by the volume and the standard deviation of the
smoothed zero-field spin average. -/
def probeField (ν : CriticalState) (w : NormalizationTest) (n : ℕ) : ℝ :=
  ((n : ℝ)^3 * rvProbe ν w n)⁻¹

/-- Along the probe field the bulk pressure has a positive power-law
limit with exponent determined by the critical magnetization ratio. -/
theorem bulk_probe {p : ℝ → ℝ} (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h))) :
    ∃ (ν : CriticalState) (w : NormalizationTest) (δ B : ℝ),
      3 < δ ∧ δ < 5 ∧ 0 < B ∧ Tendsto (probeField ν w) atTop (𝓝[>] 0) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto
        (fun n : ℕ => (n : ℝ)^3 * (p (t * probeField ν w n) - p 0)) atTop
        (𝓝 (B * t^(1 + δ⁻¹)))) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun h : ℝ => homogeneous (t * h) / homogeneous h)
        (𝓝[>] 0) (𝓝 (t ^ δ⁻¹))) := by
  obtain ⟨_,ν,Δ,δ,⟨_,hhi,_,hδ,hδ',_,_,hfield,_⟩,hratio,w,μ,hl,hΔ,_,M,hM,hcal⟩ :=
    magnetic_regular_variation
  let H := probeField ν w
  obtain ⟨c,hc,hu⟩ := rvUnit_probe (ν := ν) hl
  change Tendsto (fun n => rvProbe ν w n / rvUnit ν n) atTop (𝓝 c) at hu
  have hup := rv_scale_pos hc hu
  have hpos : ∀ᶠ n in atTop, 0 < H n := by
    filter_upwards [hup, eventually_gt_atTop 0] with n hn h
    exact inv_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr h) _) hn)
  have h0 : Tendsto H atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨rv_sample_zero (d := Δ) (by linarith) hup
      (fun r hr => rv_scale_ratio hc hu r hr (rvUnit_ratio (ν := ν) hl hΔ r hr)), hpos⟩
  have hm : Tendsto (fun n : ℕ => (n : ℝ)^3 * (H n * homogeneous (H n))) atTop (𝓝 M) := by
    refine hcal.congr' ?_
    filter_upwards [hup, eventually_gt_atTop 0] with n hu' hn
    change homogeneous (H n) / rvProbe ν w n = _
    have hn' : (0 : ℝ) < n := by positivity
    unfold H probeField
    field_simp
  have ha : 0 < δ⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨ν, w, δ, M / (1 + δ⁻¹), hδ, hδ', by positivity, h0,
    scaled_bulk (H := H) hp ha hpos ?_, hratio⟩
  intro t ht
  refine (hm.mul ((hratio t ht).comp h0)).congr' ?_
  filter_upwards [hpos] with n hn
  have hn' := (hfield _ hn).1
  simp only [Function.comp_apply]
  field_simp

end Ising3D.Per

#print axioms Ising3D.Per.bulk_probe
