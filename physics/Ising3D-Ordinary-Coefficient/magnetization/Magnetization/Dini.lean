import Magnetization.Uniform

/-! # The qualitative argument of Section 3

The inversion step only needs vanishing uniform field response. Dini's
theorem gives it from continuity at zero field, independently of the
quantitative estimate of Appendix A.
-/
open Filter Topology IsingGalois Polynomial
noncomputable section
namespace Magnetization

def fieldCurve (h y : ℝ) := if y = 0 then 1 else magnetization y h

/-- The series is continuous in temperature at a fixed positive field. -/
theorem continuous_positive_series
    (hm : ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Ioc (0:ℝ) 1, |moment n y| ≤ 1)
    {h : ℝ} (hh : 0 < h) :
    ContinuousOn (fun y => calBval y (xiOf y h)) (Set.Ioc 0 1) := by
  let q := (Real.cosh h ^ 2)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Real.one_lt_cosh.mpr hh.ne') (by decide))
  unfold calBval
  refine continuousOn_tsum ?_ (summable_geometric_of_lt_one hq.le hq1) ?_
  · intro n
    unfold Bval xiOf
    simp only [aeval_def, ← eval_map]
    fun_prop
  intro n y hy
  have hm' := hm (n+1) (by omega) y hy
  have he : Bval (n+1) y * xiOf y h ^ (n+1) =
      moment (n+1) y / 2 * q^(n+1) := by
    rw [moment, xiOf, div_mul_eq_div_div, div_pow]
    unfold q
    ring
  rw [he, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : 0 < q^(n+1))]
  exact (mul_le_of_le_one_left (by positivity) (by linarith : |moment (n+1) y| / 2 ≤ 1)).trans
    (pow_le_pow_of_le_one hq.le hq1.le (Nat.le_succ _))

theorem field_continuous
    (hm : ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Ioc (0:ℝ) 1, |moment n y| ≤ 1)
    (hc : ContinuousOn M (Set.Icc 0 1))
    {h : ℝ} (hh : 0 < h)
    (hmag : ∀ y ∈ Set.Ioc (0:ℝ) 1,
      magnetization y h = Real.tanh h * (1 + 2 * calBval y (xiOf y h)))
    (hb : ∀ y ∈ Set.Ioc (0:ℝ) 1, M y ≤ magnetization y h ∧ magnetization y h ≤ 1) :
    ContinuousOn (fieldCurve h) (Set.Icc (0:ℝ) 1) := by
  have hd : ContinuousOn (fieldCurve h) (Set.Ioc (0:ℝ) 1) := by
    have hhcont : ContinuousOn (fun y => Real.tanh h * (1 + 2 * calBval y (xiOf y h)))
        (Set.Ioc (0:ℝ) 1) := continuousOn_const.mul (continuousOn_const.add
          (continuousOn_const.mul (continuous_positive_series hm hh)))
    refine hhcont.congr ?_
    intro y hy
    simp only [fieldCurve, ite_eq_right hy.1.ne', hmag y hy]
  intro y hy
  rcases hy.1.eq_or_lt with hy0 | hp
  · have hc0 := hc y hy
    rw [ContinuousWithinAt, show M y = 1 by simp [M, ← hy0]] at hc0
    rw [ContinuousWithinAt, show fieldCurve h y = 1 by simp [fieldCurve, ← hy0]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc0 tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases hx.1.eq_or_lt with hx0 | hx0
      · simp [← hx0,M,fieldCurve]
      simpa [fieldCurve,hx0.ne'] using (hb x ⟨hx0,hx.2⟩).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases hx.1.eq_or_lt with hx0 | hx0
      · simp [← hx0,fieldCurve]
      simpa [fieldCurve,hx0.ne'] using (hb x ⟨hx0,hx.2⟩).2
  · refine (hd y ⟨hp,hy.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)]
      with x hx hx0
    exact ⟨hx0,hx.2⟩

theorem scale_field_tendsto :
    Tendsto (fun n : ℕ => 1 / Real.sqrt (n+1:ℕ)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n => (field_mem (Nat.succ_pos n)).1)⟩
  exact tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

theorem uniform_field_limit
    (hc : ContinuousOn M (Set.Icc 0 1))
    (hf : ∀ h : ℝ, 0 < h → ContinuousOn (fieldCurve h) (Set.Icc 0 1))
    (hmono : ∀ y ∈ Set.Ioc (0:ℝ) 1, MonotoneOn (magnetization y) (Set.Ioi 0))
    (hlim : ∀ y ∈ Set.Ioc (0:ℝ) 1,
      Tendsto (magnetization y) (𝓝[>] 0) (𝓝 (spontaneousMag y))) :
    TendstoUniformlyOn (fun n : ℕ => fieldCurve (1 / Real.sqrt (n+1:ℕ))) M
      atTop (Set.Icc (0:ℝ) 1) := by
  refine Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
    (fun n => hf _ (by positivity)) ?_ hc ?_
  · intro y hy m n hm
    rcases hy.1.eq_or_lt with he | hp
    · simp [fieldCurve,← he]
    simp only [fieldCurve, ite_eq_right hp.ne']
    apply hmono y ⟨hp,hy.2⟩ (by exact field_mem (Nat.succ_pos n) |>.1)
      (by exact field_mem (Nat.succ_pos m) |>.1)
    gcongr
  · intro y hy
    rcases hy.1.eq_or_lt with he | hp
    · simp [fieldCurve, M, ← he]
    simp only [fieldCurve,M,ite_eq_right hp.ne']
    exact (hlim y ⟨hp,hy.2⟩).comp scale_field_tendsto

theorem uniform_response_limit
    (h : TendstoUniformlyOn (fun n : ℕ => fieldCurve (1 / Real.sqrt (n+1:ℕ))) M
      atTop (Set.Icc (0:ℝ) 1))
    (hΔ : ∀ n : ℕ, 0 < n → 0 ≤ response (1 / Real.sqrt n)) :
    Tendsto (fun n : ℕ => response (1 / Real.sqrt n)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hΔ _ (Nat.succ_pos n))]
  refine lt_of_le_of_lt (b := ε/2) (csSup_le ((Set.nonempty_Ioc.mpr zero_lt_one).image _) ?_)
    (by linarith)
  rintro _ ⟨y,hy,rfl⟩
  have hb := hn y (Set.Ioc_subset_Icc_self hy)
  rw [dist_comm,Real.dist_eq,M,fieldCurve,ite_eq_right hy.1.ne',ite_eq_right hy.1.ne'] at hb
  exact (le_abs_self _).trans hb.le

end Magnetization
