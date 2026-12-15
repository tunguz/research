import EvansScaledCollar
import EvansVolterraContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform dependence on the horizon rate on the entire forward time axis.
The flow depends on k and t through k t. At large arguments all terms except
the stationary projection decay, and bounded arguments form a compact set. -/
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace PC3461.Evans.Horizon
open PC3461.Evans.Volterra

private theorem exp_power (n : ℕ) (d : ℝ) :
    Tendsto (fun x : ℝ => Real.exp (-x) * (x^n/d)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n 1 one_pos).div_const d
  simp only [Real.rpow_natCast, neg_one_mul, zero_div] at h
  exact h.congr (fun x => by ring)

theorem scaledFlow_limit :
    Tendsto (scaledFlow 1) atTop (𝓝 (conj (cl P))) := by
  have e₂ : Tendsto (fun t : ℝ => Real.exp (-(2*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have h : Tendsto (flow 1) atTop (𝓝 (cl P)) := by
    change Tendsto (fun t => flow 1 t) atTop (𝓝 (cl P))
    have h₀ : Tendsto (fun _ : ℝ => cl P) atTop (𝓝 (cl P)) := tendsto_const_nhds
    simpa only [flow, one_mul, mul_one, pow_one, div_one, zero_smul, add_zero] using!
      (((((h₀.add (e₂.smul_const (cl (Z-P)))).add
        (Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (nil 0))).add
        ((exp_power 1 1).smul_const (nil 1))).add
        ((exp_power 2 2).smul_const (nil 2))).add
        ((exp_power 3 6).smul_const (nil 3)))
  have hc : Continuous conj :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact (hc.tendsto _).comp h

private theorem rescale_flow (k t : ℝ) : scaledFlow k t = scaledFlow 1 (k*t) := by
  simp only [scaledFlow, flow, mul_one, one_mul, mul_assoc]

/-- If a continuous profile has a limit at infinity, dilating its argument
by a factor near one perturbs its values uniformly on the positive half-line. -/
private theorem dilate {E : Type*} [PseudoMetricSpace E] {F : ℝ → E} {p : E}
    (hc : Continuous F) (hl : Tendsto F atTop (𝓝 p)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝 1, ∀ t : ℝ, 0 ≤ t → dist (F (a*t)) (F t) ≤ ε := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (Metric.tendsto_nhds.mp hl (ε/2) (by positivity)))
  have ht := (hT T le_rfl).1
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (hc.continuousOn (s := Icc 0 (4*T)))
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  have hs : Tendsto (fun a : ℝ => dist a 1 * (2*T)) (𝓝 1) (𝓝 0) := by
    have hi : Tendsto id (𝓝 (1:ℝ)) (𝓝 1) := tendsto_id
    simpa using (hi.dist (tendsto_const_nhds (x := (1:ℝ)))).mul_const (2*T)
  filter_upwards [Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2),
    hs.eventually_lt_const hd] with a ha had
  intro t ht'
  rcases le_total t (2*T) with h | h
  · have ha' : 0 < a := by linarith [ha.1]
    have h₁ : a*t ∈ Icc 0 (4*T) :=
      ⟨mul_nonneg ha'.le ht', by linarith [mul_le_mul_of_nonneg_right ha.2.le ht']⟩
    have h₂ : t ∈ Icc 0 (4*T) := ⟨ht', by linarith⟩
    apply (hδ _ h₁ _ h₂ _).le
    rw [Real.dist_eq, ← sub_one_mul, abs_mul, abs_of_nonneg ht']
    rw [Real.dist_eq] at had
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_lt had
  · have ha' : T ≤ a*t := by linarith [mul_le_mul_of_nonneg_right ha.1.le ht']
    exact (dist_triangle_right _ _ p).trans
      (by linarith [(hT _ ha').2, (hT t (by linarith)).2])

/-- The sup-norm semigroup hypothesis in Input.horizon_continuous holds
for the scaled propagator at every continuous positive rate. -/
theorem scaled_semigroup_continuous {X : Type*} [TopologicalSpace X]
    (a : X → Input Jet) {k : X → ℝ} (hc : Continuous k) (hp : ∀ x, 0 < k x)
    (hf : ∀ x, (a x).flow = scaledFlow (k x)) :
    Continuous fun x => (a x).semigroup := by
  rw [continuous_iff_continuousAt]
  intro y
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  have h : Tendsto (fun x => k x / k y) (𝓝 y) (𝓝 1) := by
    simpa only [div_self (hp y).ne'] using (hc.tendsto y).div_const (k y)
  filter_upwards [h.eventually (dilate (scaled_cont 1) scaledFlow_limit
    (half_pos he))] with x hx
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  apply (BoundedContinuousFunction.dist_le (half_pos he).le).mpr
  intro t
  change dist ((a x).flow t.val) ((a y).flow t.val) ≤ _
  rw [hf, hf, rescale_flow (k x), rescale_flow (k y)]
  have htx := hx (k y * t.val) (mul_nonneg (hp y).le t.property)
  rwa [← mul_assoc, div_mul_cancel₀ _ (hp y).ne'] at htx

#print axioms scaledFlow_limit
#print axioms scaled_semigroup_continuous
end PC3461.Evans.Horizon
