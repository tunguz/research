import RVApprox
import RVBuffer
import RVLap
import RVPos
import RVScalar

/-! Calibration at one field per mesh. For each compact source, first
take the mesh limit using the Laplace bound. The normalized truncation
error then vanishes in the limit of large buffers. -/

namespace Ising3D
open Filter Real IsingI.Magnetic
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {Δ : ℝ}

private theorem rv_buffer_ratio (hl : IsFullScalingLimit ν p μ)
    (hΔ : HasScalingExponent ν p Δ)
    {c : ℝ} (hc : 0 < c)
    (hu : Tendsto (fun n => rvProbe ν p n / rvUnit ν n) atTop (𝓝 c))
    (L : ℕ) (hL : 0 < L) :
    Tendsto (fun n : ℕ => rvUnit ν (L*n) / rvProbe ν p n)
      atTop (𝓝 ((L : ℝ)^(-Δ) / c)) := by
  have hv := rvUnit_ratio (ν := ν) hl hΔ L (by positivity)
  refine (hv.div hu hc.ne').congr fun n => ?_
  simp only [Pi.div_apply, ← Nat.cast_mul, Nat.floor_natCast]
  exact div_div_div_cancel_right₀ (rvUnit_pos ν n).ne' _ _

/-- In the actual lattice units of a fixed CLMX probe, the scaled
positive-field response tends to a strictly positive finite constant. -/
theorem rv_calibration (hl : IsFullScalingLimit ν p μ)
    (hΔ : HasScalingExponent ν p Δ) (hd : 0 < Δ) :
    ∃ M : ℝ, 0 < M ∧ Tendsto (rvResponse (rvProbe ν p)) atTop (𝓝 M) := by
  obtain ⟨c, hc, hu⟩ := rvUnit_probe (ν := ν) hl
  change Tendsto (fun n => rvProbe ν p n / rvUnit ν n) atTop (𝓝 c) at hu
  obtain ⟨f, b, hf, hf0, hb, hmass⟩ := rv_mass
  obtain ⟨C, _, hbuf⟩ := rv_buffer ν p hf hf0
  let S (n : ℕ) := rvMass (n : ℝ)⁻¹ f
  have hS : Tendsto S atTop (𝓝 b) := hmass.comp rv_mesh
  let g (n : ℕ) := S n * rvResponse (rvProbe ν p) n
  have hg : ∃ A : ℝ, Tendsto g atTop (𝓝 A) := by
    refine rv_from_approximation (B := b * C / c) hd ?_
    intro L hL
    obtain ⟨q, hq, he⟩ := hbuf L hL
    refine ⟨fun n => tilted (normalizedFieldLaw ν p (n : ℝ)⁻¹) f q,
      fun n => S n * (C * rvUnit ν (L*n) / rvProbe ν p n), tilted μ f q,
      (tendsto_tilted (ν := ν) hl hf hq).comp rv_mesh, ?_, ?_⟩
    · have ht := hS.mul ((rv_buffer_ratio (ν := ν) hl hΔ hc hu L hL).const_mul C)
      rw [show b * (C * ((L : ℝ)^(-Δ) / c)) = b * C / c * (L : ℝ)^(-Δ) by ring] at ht
      exact ht.congr fun n => by simp only [← mul_div_assoc]
    · filter_upwards [eventually_gt_atTop 0, rv_scale_pos hc hu] with n hn hn'
      exact he n hn hn'
  obtain ⟨A,hA⟩ := hg
  have hlim : Tendsto (rvResponse (rvProbe ν p)) atTop (𝓝 (A/b)) := by
    refine (hA.div hS hb.ne').congr' ?_
    filter_upwards [hS.eventually_const_lt hb] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  obtain ⟨k,hk,hk'⟩ := rv_norm_pos ν hc hu
  exact ⟨A/b, hk.trans_le (ge_of_tendsto hlim hk'), hlim⟩

/-- Dilation of the CLMX probe fixes the exponent of every field ratio. -/
theorem rv_of_full (hl : IsFullScalingLimit ν p μ)
    (hΔ : HasScalingExponent ν p Δ) (hd : 0 < Δ) (h3 : Δ < 3) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun h => homogeneous (t*h) / homogeneous h) (𝓝[>] 0)
      (𝓝 (t ^ (Δ/(3-Δ)))) := by
  obtain ⟨c,hc,hu⟩ := rvUnit_probe (ν := ν) hl
  change Tendsto (fun n => rvProbe ν p n / rvUnit ν n) atTop (𝓝 c) at hu
  obtain ⟨M,hM,hcal⟩ := rv_calibration (ν := ν) hl hΔ hd
  exact rv_of_samples hd h3 hM (rv_scale_pos hc hu)
    (fun r hr => rv_scale_ratio hc hu r hr (rvUnit_ratio (ν := ν) hl hΔ r hr))
    hcal homogeneous_mono t ht

end Ising3D

#print axioms Ising3D.rv_calibration
#print axioms Ising3D.rv_of_full
