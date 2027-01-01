import RVNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Approximation on increasingly wide buffers, and transfer to test units. -/
open Filter Real QFTModel.Ising3D
open scoped Topology

namespace Ising3D

/-- A limit for each fixed buffer, with errors vanishing as the buffer grows. -/
theorem rv_from_approximation {g : ℕ → ℝ} {B d : ℝ} (hd : 0 < d)
    (ha : ∀ L : ℕ, 0 < L → ∃ (w E : ℕ → ℝ) (b : ℝ),
      Tendsto w atTop (𝓝 b) ∧ Tendsto E atTop (𝓝 (B * (L : ℝ) ^ (-d))) ∧
      ∀ᶠ n in atTop, |w n - g n| ≤ E n) :
    ∃ c : ℝ, Tendsto g atTop (𝓝 c) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ?_)
  intro ε hε
  have ht : Tendsto (fun L : ℕ => B * (L : ℝ) ^ (-d)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hd).comp
      tendsto_natCast_atTop_atTop).const_mul B)
  obtain ⟨L, hl, hL⟩ := ((ht.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨w,E,b,hw,hE,he⟩ := ha L hL
  obtain ⟨N, hn⟩ := eventually_atTop.mp
    ((he.and (hE.eventually (gt_mem_nhds hl))).and
      (Metric.tendsto_nhds.mp hw (ε/4) (by positivity)))
  refine ⟨N, fun m hm n hn' => ?_⟩
  have one (k : ℕ) (hk : N ≤ k) : dist (g k) b < ε / 2 := by
    obtain ⟨⟨h1,h2⟩,h3⟩ := hn k hk
    have h4 : dist (g k) (w k) ≤ E k := by rw [dist_comm,Real.dist_eq]; exact h1
    linarith only [dist_triangle (g k) (w k) b, h2, h3, h4]
  linarith only [dist_triangle_right (g m) (g n) b, one m hm, one n hn']

variable {ν : CriticalState} {u : ℕ → ℝ} {c : ℝ}

theorem rv_scale_pos (hc : 0 < c)
    (hu : Tendsto (fun n => u n / rvUnit ν n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 0 < u n := by
  filter_upwards [hu.eventually (lt_mem_nhds hc)] with n hn
  exact (div_pos_iff_of_pos_right (rvUnit_pos ν n)).mp hn

theorem rv_scale_ratio (hc : 0 < c)
    (hu : Tendsto (fun n => u n / rvUnit ν n) atTop (𝓝 c))
    {d : ℝ} (r : ℝ) (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => rvUnit ν ⌊r * (n : ℝ)⌋₊ / rvUnit ν n)
      atTop (𝓝 (r ^ (-d)))) :
    Tendsto (fun n : ℕ => u ⌊r * (n : ℝ)⌋₊ / u n) atTop (𝓝 (r ^ (-d))) := by
  have hf : Tendsto (fun n : ℕ => ⌊r * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have ht := ((hu.comp hf).mul h).div hu hc.ne'
  rw [mul_comm c, mul_div_cancel_right₀ _ hc.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [rv_scale_pos hc hu] with n hn
  simp only [Function.comp_apply, Pi.div_apply]
  have hp := rvUnit_pos ν n
  have hq := rvUnit_pos ν ⌊r * (n : ℝ)⌋₊
  field_simp

end Ising3D
