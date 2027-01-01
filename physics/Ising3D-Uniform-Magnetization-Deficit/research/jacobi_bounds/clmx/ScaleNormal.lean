import MagMGF
import MagLimit
import IsingI.Barrier.Tangent
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Local uniform compactness of the rescaled magnetization generating functions

The finite-volume pressure bound controls each complex disk. We retain
locally uniform convergence on extraction, then identify the real
logarithm of every such limit from the partition function identity.
-/

open Filter Metric Set Topology

namespace Ising3D.Per

/-- Include the finitely many terms preceding each eventual disk bound. -/
private theorem scale_disk_bound (F : ℕ → ℂ → ℂ) (hF : ∀ n, Differentiable ℂ (F n))
    (R : ℝ) (hb : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖F n z‖ ≤ C) :
    ∃ C : ℝ, ∀ n, ∀ z : ℂ, ‖z‖ ≤ R → ‖F n z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  choose B hB using fun n =>
    (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn (hF n).continuous.continuousOn
  obtain ⟨M, hM⟩ := ((finite_Iio N).image B).bddAbove
  refine ⟨max C M, fun n z hz => ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (hN n hn z hz).trans (le_max_left _ _)
  · exact (hB n z (by simpa using hz)).trans
      ((hM (mem_image_of_mem B hn)).trans (le_max_right _ _))

/-- A locally bounded sequence of entire functions has a subsequence converging
locally uniformly on the whole complex plane. -/
private theorem scale_ascoli (F : ℕ → ℂ → ℂ) (hF : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖F n z‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧
      TendstoLocallyUniformly (fun n => F (φ n)) f atTop := by
  let u : ℕ → C(ℂ, ℂ) := fun n => ⟨F n, (hF n).continuous⟩
  have hbound (x : ℂ) : ∃ C : ℝ, ∀ n, ∀ z ∈ ball x 1, ‖F n z‖ ≤ C := by
    obtain ⟨C, hC⟩ := scale_disk_bound F hF (‖x‖ + 1) (hb _ (by positivity))
    refine ⟨C, fun n z hz => hC n z ?_⟩
    apply (norm_le_norm_add_norm_sub x z).trans
    exact add_le_add le_rfl (by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.1 hz).le)
  have heq : Equicontinuous (fun g : range u => (g.val : ℂ → ℂ)) := by
    intro x
    obtain ⟨C, hC⟩ := hbound x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hsmall : ∀ᶠ z in 𝓝 x, (C + C) / 1 * dist z x < ε :=
      (continuous_const.mul (continuous_id.dist continuous_const)).continuousAt.eventually
        (eventually_lt_nhds (by simpa using hε))
    filter_upwards [ball_mem_nhds x one_pos, hsmall] with z hz hzε g
    rcases g with ⟨_, n, rfl⟩
    change dist (F n x) (F n z) < ε
    rw [dist_comm]
    refine lt_of_le_of_lt
      (Complex.dist_le_div_mul_dist_of_mapsTo_ball (hF n).differentiableOn ?_ hz) hzε
    intro w hw
    exact mem_closedBall.2 ((dist_le_norm_add_norm _ _).trans
      (add_le_add (hC n w hw) (hC n x (mem_ball_self one_pos))))
  have hc : IsCompact (closure (range u)) := by
    have he : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := ℂ) (β := ℂ)) := by
      refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
      rw [ContinuousMap.range_toUniformOnFunIsCompact]
      exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(ℂ, ℂ) => (g : ℂ → ℂ)) (𝔖 := {K | IsCompact K})
      (fun _ h => h) he (fun K _ => heq.equicontinuousOn K) ?_
    intro K hK x hx
    obtain ⟨C, hC⟩ := hbound x
    refine ⟨closedBall 0 C, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨n, rfl⟩
    change F n x ∈ closedBall 0 C
    simpa using hC n x (mem_ball_self one_pos)
  obtain ⟨f, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := u) (fun n => subset_closure (mem_range_self n))
  exact ⟨φ, f, hφ, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim⟩

/-- Every sequence of growing sides admits a locally uniformly convergent
subsequence of rescaled moment generating functions. -/
theorem scale_normal {p : ℝ → ℝ} {H : ℕ → ℝ} {B q : ℝ}
    (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    (hH : ∀ᶠ n in atTop, 0 < H n)
    (hlim : ∀ t : ℝ, 0 ≤ t → Tendsto
      (fun n : ℕ => (n : ℝ)^3 * (p (t * H n) - p 0)) atTop (𝓝 (B * t^q)))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧
      TendstoLocallyUniformly (fun j => magF (ψ (φ j)) (H (ψ (φ j)))) f atTop := by
  refine scale_ascoli (fun n => magF (ψ n) (H (ψ n))) (fun n => magF_diff _ _) ?_
  intro R hR
  refine ⟨2 * Real.exp (B * R^q + 1), ?_⟩
  have hdisk : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖magF n (H n) z‖ ≤ 2 * Real.exp (B * R^q + 1) := by
    filter_upwards [eventually_gt_atTop 0, hH,
      (hlim R hR.le).eventually_lt_const (lt_add_of_pos_right _ one_pos)] with n hn hHn hb
    intro z hz
    have hm := excess_mono hp n hn 0 (R * H n) le_rfl (mul_pos hR hHn).le
    have hx : pressure (R * H n) n - pressure 0 n ≤ p (R * H n) - p 0 := by
      linarith only [hm]
    have hinc := mul_le_mul_of_nonneg_left hx (show 0 ≤ (n : ℝ)^3 by positivity)
    exact (magF_bound n (H n) R z hz).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hinc.trans hb.le)) (by norm_num))
  exact hψ.tendsto_atTop.eventually hdisk

private theorem scale_pressure_min (n : ℕ) (h : ℝ) : pressure 0 n ≤ pressure h n := by
  by_cases hn : n = 0
  · simp [pressure, hn]
  let : NeZero n := ⟨hn⟩
  rw [pressure, pressure, dite_eq_right hn, dite_eq_right hn]
  exact div_le_div_of_nonneg_right
    (sub_nonneg.mp (IsingI.Barrier.P_nonneg (J n) (fun _ => h))) (by positivity)

/-- Properties of every locally uniform limit, including the real
logarithm that gives the limiting periodic pressure increment. -/
theorem scale_limit {H : ℕ → ℝ} {φ : ℕ → ℕ} {f : ℂ → ℂ}
    (hf : TendstoLocallyUniformly (fun j => magF (φ j) (H (φ j))) f atTop) :
    Differentiable ℂ f ∧ f 0 = 1 ∧ (∀ t : ℝ, 1 ≤ (f t).re ∧ (f t).im = 0) ∧
      ∀ t : ℝ, Tendsto (fun j => (φ j : ℝ)^3 *
        (pressure (t * H (φ j)) (φ j) - pressure 0 (φ j))) atTop
        (𝓝 (Real.log (f t).re)) := by
  have hl := hf.tendstoLocallyUniformlyOn (s := univ)
  have hpt (z : ℂ) := hl.tendsto_at (mem_univ z)
  have hre (t : ℝ) : Tendsto
      (fun j => Real.exp ((φ j : ℝ)^3 *
        (pressure (t * H (φ j)) (φ j) - pressure 0 (φ j))))
      atTop (𝓝 (f t).re) := by
    simpa only [Function.comp_def, magF_real, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (f t)).comp (hpt t)
  have hpos (t : ℝ) : 1 ≤ (f t).re :=
    ge_of_tendsto' (hre t) (fun j => Real.one_le_exp (mul_nonneg (by positivity)
      (sub_nonneg.mpr (scale_pressure_min _ _))))
  refine ⟨differentiableOn_univ.mp (hl.differentiableOn
    (Eventually.of_forall fun j => (magF_diff _ _).differentiableOn) isOpen_univ), ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (hpt 0)
    have h0 (n : ℕ) : magF n (H n) 0 = 1 := by simpa using magF_real n (H n) 0
    simpa only [h0] using (tendsto_const_nhds (x := (1 : ℂ)) (f := (atTop : Filter ℕ)))
  · intro t
    refine ⟨hpos t, ?_⟩
    apply tendsto_nhds_unique ((Complex.continuous_im.tendsto (f t)).comp (hpt t))
    simpa only [Function.comp_def, magF_real, Complex.ofReal_im] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  · intro t
    simpa only [Real.log_exp] using ((hre t).log (zero_lt_one.trans_le (hpos t)).ne')

end Ising3D.Per
