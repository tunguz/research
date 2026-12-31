import Magnetization.Phase

/-!
# Concentration of the Poisson kernel

At angular separation bounded away from zero the kernel is bounded by
a constant times `u = tanh h`. Near the diagonal, uniform continuity
controls the oscillation of any continuous test function.
-/

namespace Magnetization

private theorem fold_bounds (z : Circle) : 0 ≤ fold z ∧ fold z ≤ 1 := by
  have h := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe, abs_le] at h
  unfold fold
  constructor <;> linarith

theorem poisson_den_pos {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (v : Circle) :
    0 < 1 - fold v * (1 - u ^ 2) := by
  have h := mul_le_of_le_one_left (show 0 ≤ 1 - u ^ 2 by nlinarith) (fold_bounds v).2
  nlinarith

theorem poisson_continuous {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    Continuous (fun p : Circle × Circle ↦ poisson u p.1 p.2) := by
  have hc : Continuous (fun z : Circle ↦ fold z) :=
    (continuous_const.add (Complex.continuous_re.comp continuous_subtypeVal)).div_const 2
  exact continuous_const.div (continuous_const.sub
    ((hc.comp (continuous_fst.div' continuous_snd)).mul continuous_const))
    (fun p ↦ (poisson_den_pos hu hu1 (p.1 / p.2)).ne')

/-- The squared chord length determines the loss from the spectral endpoint. -/
theorem dist_sq_fold (z w : Circle) : dist z w ^ 2 = 4 * (1 - fold (z / w)) := by
  have hd : dist z w = ‖((z / w : Circle) : ℂ) - 1‖ := by
    change dist (z : ℂ) (w : ℂ) = _
    rw [dist_eq_norm, Circle.coe_div, div_sub_one w.coe_ne_zero, norm_div, Circle.norm_coe,
      div_one]
  rw [hd, Complex.norm_sub_one_sq_eq_of_norm_eq_one (Circle.norm_coe _), fold]
  ring

theorem poisson_off_diagonal {u δ : ℝ} (hu : 0 < u) (hu1 : u < 1) (hδ : 0 < δ)
    {z w : Circle} (hzw : δ ≤ dist z w) : poisson u z w ≤ 4 * u / δ ^ 2 := by
  have hdist := pow_le_pow_left₀ hδ.le hzw 2
  rw [dist_sq_fold] at hdist
  have h : δ ^ 2 ≤ 4 * (1 - fold (z / w) * (1 - u ^ 2)) := by
    nlinarith [mul_nonneg (fold_bounds (z / w)).1 (sq_nonneg u)]
  rw [poisson, div_le_div_iff₀ (poisson_den_pos hu hu1 _) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h hu.le]

/-- Uniform control before integration, valid also for signed test functions. -/
theorem poisson_approx {f : Circle → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ u : ℝ, 0 < u → u < 1 → ∀ z w : Circle,
      f z * poisson u z w ≤ (f w + ε) * poisson u z w + C * u := by
  obtain ⟨B, hB⟩ := Metric.isBounded_range_iff.mp (isCompact_range hf).isBounded
  have hB₀ : 0 ≤ B := dist_nonneg.trans (hB 1 1)
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  refine ⟨4 * B / δ ^ 2, fun u hu hu1 z w ↦ ?_⟩
  have hp : 0 ≤ poisson u z w := (div_pos hu (poisson_den_pos hu hu1 _)).le
  rw [← sub_le_iff_le_add', ← sub_mul]
  rcases lt_or_ge (dist z w) δ with hzw | hzw
  · have h := hclose hzw
    rw [Real.dist_eq, abs_lt] at h
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp).trans (by positivity)
  · have h := hB z w
    rw [Real.dist_eq, abs_le] at h
    calc
      _ ≤ B * (4 * u / δ ^ 2) :=
        mul_le_mul (by linarith) (poisson_off_diagonal hu hu1 hδ hzw) hp hB₀
      _ = _ := by ring

end Magnetization
