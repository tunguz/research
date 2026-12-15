import EvansGeometryRadial

/-! All spatial and mixed spatial-time entries of the normalized metric
are affine in c = 1 − (1 − t)². This property survives the tangential
Lie derivative of the averaged, radially constant generator. -/
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PC3461.Evans.Geometry

theorem metric_affine (t μ : ℝ) {i j : Tangent} (h : i ≠ 0 ∨ j ≠ 0) :
    metric t μ i j = (1-cross t)*metric 0 μ i j + cross t*metric 1 μ i j := by
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [metric, fibre, cross] <;> ring

private theorem metric_diff (t : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1) (i j : Tangent) :
    DifferentiableAt ℝ (fun u => metric t u i j) μ := by
  have hv : 1-μ^2 ≠ 0 := by
    have h := mul_pos (show 0 < 1+μ by linarith [hm.1]) (show 0 < 1-μ by linarith [hm.2])
    linarith
  fin_cases i <;> fin_cases j <;> norm_num [metric] <;> fun_prop (disch := first | exact hv | norm_num)

theorem dmetric_affine (t : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1) {i j : Tangent}
    (h : i ≠ 0 ∨ j ≠ 0) :
    deriv (fun a => metric t a i j) μ =
      (1-cross t) * deriv (fun a => metric 0 a i j) μ +
      cross t * deriv (fun a => metric 1 a i j) μ := by
  have h₀ := (metric_diff 0 hm i j).hasDerivAt.const_mul (1-cross t)
  have h₁ := (metric_diff 1 hm i j).hasDerivAt.const_mul (cross t)
  exact ((h₀.add h₁).congr_of_eventuallyEq
    (Eventually.of_forall (fun a => metric_affine t a h))).deriv

variable {d : ℝ}

def Radial.tangentLie (g : Radial d) (s t τ μ : ℝ) (i j : Tangent) :=
  deriv (fun a => metric t a i j) μ * mean ((g.V 2).val s τ μ) +
  ∑ l, (metric t μ l j * mean ((g.V l).D i s τ μ) +
         metric t μ i l * mean ((g.V l).D j s τ μ))

theorem Radial.spatial_affine (g : Radial d) (hd : d ≤ 1) (dec : g.fibreDecay)
    {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) d) (ht : t ∈ Ioo (0:ℝ) d)
    (τ : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1)
    {i j : Tangent} (hi : i ≠ 0) (hj : j ≠ 0) :
    mean (g.lie t τ μ i j) =
      (1-cross t) * g.tangentLie s 0 τ μ i j + cross t * g.tangentLie s 1 τ μ i j := by
  rw [mean_lie, g.normal_zero hd dec ht τ μ hm, mul_zero, zero_add,
    g.tangent_constant hd dec _ ht hs τ μ hm, dmetric_affine t hm (Or.inl hi)]
  unfold tangentLie
  rw [mul_add (1-cross t), mul_add (cross t), add_add_add_comm
    ((1-cross t) * _) _ (cross t * _), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro l _
  rw [g.derivative_constant hd dec l i ht hs τ hm,
      g.derivative_constant hd dec l j ht hs τ hm,
      metric_affine t μ (show l ≠ 0 ∨ j ≠ 0 from Or.inr hj),
      metric_affine t μ (show i ≠ 0 ∨ l ≠ 0 from Or.inl hi)]
  ring

private theorem affine_zero {a b : ℝ}
    (h : Tendsto (fun t => ((1-cross t)*a + cross t*b)/t) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    a = 0 ∧ b = 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Tendsto cross (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hcont : Continuous cross := by unfold cross; fun_prop
    simpa [cross] using hcont.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have h0 : Tendsto (fun t => (1-cross t)*a + cross t*b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he := h.mul ht
    rw [zero_mul] at he
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with t htp
    exact div_mul_cancel₀ _ (show 0 < t from htp).ne'
  have ha : a = 0 := by
    have he := tendsto_nhds_unique (((hc.const_sub 1).mul_const a).add (hc.mul_const b)) h0
    simpa using he
  subst a
  have hd : Tendsto (fun t => (2-t)*b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t htp
    have hp : 0 < t := htp
    unfold cross
    field_simp
    ring
  have he := tendsto_nhds_unique ((ht.const_sub 2).mul_const b) hd
  exact ⟨rfl, by linarith⟩

/-- An averaged spatial component of a pure gauge in radial gauge which
is o(y) at the inner end must vanish everywhere on the same collar. -/
theorem Radial.spatial_zero (g : Radial d) (hd : d ≤ 1) (dec : g.fibreDecay)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) d)
    (τ : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1)
    {i j : Tangent} (hi : i ≠ 0) (hj : j ≠ 0)
    (h : Tendsto (fun r => mean (g.lie r τ μ i j)/r) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    mean (g.lie t τ μ i j) = 0 := by
  have he : Tendsto (fun r =>
      ((1-cross r)*g.tangentLie t 0 τ μ i j + cross r*g.tangentLie t 1 τ μ i j)/r)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with u hu
    rw [g.spatial_affine hd dec ht hu τ hm hi hj]
  obtain ⟨ha,hb⟩ := affine_zero he
  rw [g.spatial_affine hd dec ht ht τ hm hi hj, ha, hb, mul_zero, mul_zero, add_zero]

#print axioms metric_affine
#print axioms dmetric_affine
#print axioms Radial.spatial_affine
#print axioms Radial.spatial_zero
end PC3461.Evans.Geometry
