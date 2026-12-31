import Ising.Shared.Foundations.Prelude

/-!
# Stability of the magnetization and susceptibility at positive field

In the folded Lee–Yang representation both finite and infinite volume use
the same series in `w = sech² h`. For `h > 0` the differentiated series still
admits a summable majorant. Thus eventual coefficient agreement passes to
both the magnetization and its derivative at each fixed positive field.
-/

open Filter Topology
noncomputable section

namespace Magnetization

/-- The magnetization represented by a sequence of normalized moments. -/
def fieldSeries (c : ℕ → ℝ) (h : ℝ) : ℝ :=
  Real.tanh h * (1 + ∑' n : ℕ, c (n+1) * (1 / Real.cosh h ^ 2) ^ (n+1))

private def sechSq (h : ℝ) := 1 / Real.cosh h ^ 2
private def tailSum (c : ℕ → ℝ) (w : ℝ) := ∑' n : ℕ, c (n+1) * w ^ (n+1)
private def tailSlope (c : ℕ → ℝ) (w : ℝ) :=
  ∑' n : ℕ, c (n+1) * (((n : ℝ) + 1) * w ^ n)

private theorem sechSq_lt {h : ℝ} (hh : 0 < h) : ‖sechSq h‖ < 1 := by
  have hc := Real.one_lt_cosh.mpr hh.ne'
  rw [sechSq, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]
  nlinarith

private theorem summable_slope {w : ℝ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) * w ^ n := by
  simpa only [pow_one, add_mul, one_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 hw).add (summable_geometric_of_norm_lt_one hw)

private theorem hasDerivAt_tailSum {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ 1)
    {w : ℝ} (hw : ‖w‖ < 1) : HasDerivAt (tailSum b) (tailSlope b w) w := by
  obtain ⟨r, hr, hr'⟩ := exists_between hw
  have hr0 := (norm_nonneg w).trans_lt hr
  have hu := summable_slope (w := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr0])
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball 0 r) (y₀ := (0 : ℝ))
    (g := fun (n : ℕ) (x : ℝ) => b (n+1) * x ^ (n+1))
    (g' := fun (n : ℕ) (x : ℝ) => b (n+1) * (((n : ℝ) + 1) * x ^ n))
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected ?_ ?_
    (Metric.mem_ball_self hr0) (by simp) (mem_ball_zero_iff.mpr hr)
  · intro n x _
    simpa only [Nat.add_sub_cancel, Nat.cast_add_one] using
      (hasDerivAt_pow (n+1) x).const_mul (b (n+1))
  · intro n x hx
    have hxr : |x| ≤ r := by simpa using (mem_ball_zero_iff.mp hx).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (n : ℝ) + 1)]
    exact (mul_le_of_le_one_left (by positivity) (hb (n+1))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxr n) (by positivity))

private theorem hasDerivAt_fieldSeries {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ 1)
    {h : ℝ} (hh : 0 < h) :
    HasDerivAt (fieldSeries b)
      (deriv Real.tanh h * (1 + tailSum b (sechSq h)) +
        Real.tanh h * (tailSlope b (sechSq h) * deriv sechSq h)) h := by
  have ht : DifferentiableAt ℝ Real.tanh h := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact (Real.hasDerivAt_sinh h).differentiableAt.div
      (Real.hasDerivAt_cosh h).differentiableAt (Real.cosh_pos h).ne'
  have hw : DifferentiableAt ℝ sechSq h :=
    ((hasDerivAt_const h (1 : ℝ)).fun_div ((Real.hasDerivAt_cosh h).fun_pow 2)
      (pow_ne_zero 2 (Real.cosh_pos h).ne')).differentiableAt
  exact ht.hasDerivAt.fun_mul
    (((hasDerivAt_tailSum hb (sechSq_lt hh)).comp h hw.hasDerivAt).const_add 1)

/-- The positive-field magnetization series is differentiable. -/
theorem fieldSeries_differentiableAt {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ 1)
    {h : ℝ} (hh : 0 < h) : DifferentiableAt ℝ (fieldSeries b) h :=
  (hasDerivAt_fieldSeries hb hh).differentiableAt

/-- The field times the susceptibility is at most the magnetization.
The series in `sech² h` decreases with the field for nonnegative moments. -/
theorem fieldSeries_bound {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ 1) (hn : ∀ n, 0 ≤ b n)
    {h : ℝ} (hh : 0 < h) : h * deriv (fieldSeries b) h ≤ fieldSeries b h := by
  have hc := Real.cosh_pos h
  have hs := Real.sinh_nonneg_iff.mpr hh.le
  have ht : 0 ≤ Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg hs hc.le
  have hdt : h * deriv Real.tanh h ≤ Real.tanh h := by
    rw [funext Real.tanh_eq_sinh_div_cosh,
      ((Real.hasDerivAt_sinh h).fun_div (Real.hasDerivAt_cosh h) hc.ne').deriv]
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
    have hbound := (Real.self_le_sinh_iff.mpr hh.le).trans
      (le_mul_of_one_le_left hs (Real.one_le_cosh h))
    field_simp
    exact hbound
  have hw : 0 ≤ sechSq h := by unfold sechSq; positivity
  have hdw : deriv sechSq h ≤ 0 := by
    unfold sechSq
    rw [((hasDerivAt_const h (1 : ℝ)).fun_div
      ((Real.hasDerivAt_cosh h).fun_pow 2) (pow_ne_zero 2 hc.ne')).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply sub_nonpos.mpr
    rw [zero_mul]
    positivity
  have htail : 0 ≤ tailSum b (sechSq h) :=
    tsum_nonneg fun n => mul_nonneg (hn _) (pow_nonneg hw _)
  have hslope : 0 ≤ tailSlope b (sechSq h) :=
    tsum_nonneg fun n => mul_nonneg (hn _) (by positivity)
  rw [(hasDerivAt_fieldSeries hb hh).deriv]
  calc
    _ ≤ h * (deriv Real.tanh h * (1 + tailSum b (sechSq h))) :=
      mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos ht (mul_nonpos_of_nonneg_of_nonpos hslope hdw))) hh.le
    _ ≤ fieldSeries b h := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdt (add_nonneg zero_le_one htail)

private theorem tendsto_weighted_sum {c : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hc : ∀ j n, |c j n| ≤ 1) (he : ∀ n, ∀ᶠ j in atTop, c j n = b n)
    {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (fun j => ∑' n : ℕ, c j (n+1) * u n) atTop (𝓝 (∑' n : ℕ, b (n+1) * u n)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun j n => c j (n+1) * u n)
    (g := fun n => b (n+1) * u n) hu.abs ?_ (Eventually.of_forall fun j n => ?_)
  · intro n
    exact tendsto_const_nhds.congr' ((he (n+1)).mono fun j hj => by simp [hj])
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc j (n+1))

/-- Pointwise convergence of magnetizations and susceptibilities from the
uniform moment bound and stabilization at every fixed order. -/
theorem tendsto_fieldSeries {c : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hc : ∀ j n, |c j n| ≤ 1) (hb : ∀ n, |b n| ≤ 1)
    (he : ∀ n, ∀ᶠ j in atTop, c j n = b n) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun j => fieldSeries (c j) h) atTop (𝓝 (fieldSeries b h)) ∧
    Tendsto (fun j => deriv (fieldSeries (c j)) h) atTop (𝓝 (deriv (fieldSeries b) h)) := by
  have hw := sechSq_lt hh
  have hs := tendsto_weighted_sum hc he
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hw))
  have hd := tendsto_weighted_sum hc he (summable_slope hw)
  constructor
  · exact (hs.const_add 1).const_mul (Real.tanh h)
  · simp only [(hasDerivAt_fieldSeries hb hh).deriv,
      fun j => (hasDerivAt_fieldSeries (hc j) hh).deriv]
    exact ((hs.const_add 1).const_mul (deriv Real.tanh h)).add
      ((hd.mul_const (deriv sechSq h)).const_mul (Real.tanh h))

end Magnetization
