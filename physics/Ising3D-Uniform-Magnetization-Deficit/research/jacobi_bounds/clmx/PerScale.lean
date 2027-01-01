import RegularVariation

/-! The magnetic length picks a scale H at which N³ H m(H)
stays bounded away from both zero and infinity. A second, smaller
fixed multiple distinguishes the bulk power from a quadratic. -/

namespace Ising3D.Per
open Filter Real IsingI.Magnetic
open scoped Topology

theorem field_scales :
    ∃ (H : ℕ → ℝ) (M a : ℝ), 0 < M ∧ a < 1/2 ∧
      (∀ᶠ n in atTop, 0 < H n) ∧
      Tendsto (fun n : ℕ => (n : ℝ)^3 * (H n * homogeneous (H n))) atTop (𝓝 M) ∧
      ∀ r : ℝ, 0 < r →
        Tendsto (fun n : ℕ => (n : ℝ)^3 * (r * H n * homogeneous (r * H n)))
          atTop (𝓝 (r * M * r^a)) := by
  obtain ⟨_,ν,Δ,δ,⟨_,hhi,_,hδ,_,_,_,hfield,_⟩,hratio,p,μ,hl,hΔ,_,M,hM,hcal⟩ :=
    magnetic_regular_variation
  let u := rvProbe ν p
  let H (n : ℕ) := ((n : ℝ)^3 * u n)⁻¹
  obtain ⟨c,hc,hu⟩ := rvUnit_probe (ν := ν) hl
  change Tendsto (fun n => u n / rvUnit ν n) atTop (𝓝 c) at hu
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
    change homogeneous (H n) / u n = _
    have hn' : (0:ℝ) < n := by positivity
    unfold H
    field_simp
  have ha : δ⁻¹ < 1/2 := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  refine ⟨H, M, δ⁻¹, hM, ha, hpos, hm, ?_⟩
  intro r hr
  refine ((hm.const_mul r).mul ((hratio r hr).comp h0)).congr' ?_
  filter_upwards [hpos] with n hn
  have hn' := (hfield _ hn).1
  simp only [Function.comp_apply]
  field_simp

/-- Since a < 1/2 the test r = w² already suffices. -/
theorem separate {a M : ℝ} (ha : a < 1/2) (hM : 0 < M) (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧ 2*r ≤ 1 ∧ (2*r)^2 * Real.exp B < r * M * r^a := by
  obtain ⟨w,hw,hw'⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ) < 1/2) (show 0 < M / (4 * Real.exp B) by positivity))
  obtain ⟨hs,ht⟩ := lt_min_iff.mp hw'
  have hw2 : w^2 < 1/2 := by nlinarith
  have hw0 : 0 < w^2 := sq_pos_of_pos hw
  have hpow : w < (w^2)^a := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hw0 (by linarith : w^2 < 1) ha
    rwa [← Real.sqrt_eq_rpow, Real.sqrt_sq hw.le] at h
  refine ⟨w^2,hw0,by linarith,?_⟩
  have hprod := (lt_div_iff₀ (by positivity : 0 < 4 * Real.exp B)).mp ht
  calc
    _ = w^2 * (w * (4 * Real.exp B)) * w := by ring
    _ < w^2 * M * w := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprod hw0) hw
    _ < _ := mul_lt_mul_of_pos_left hpow (mul_pos hw0 hM)

end Ising3D.Per
#print axioms Ising3D.Per.field_scales
