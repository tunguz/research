import Magnetization.Entropy
import Magnetization.Scales
import Magnetization.AngularLog

/-!
# The angular integral of the Taylor remainder

The entropy reserve leaves a Gaussian in the angular variable and an
exponential in the scale. The factor `r * θ ^ 2` from the second-order
Taylor estimate cancels the loss at small radii.
-/

namespace Magnetization

open Real

private theorem angular_majorant {c n a r L θ D F : ℝ} (hn : 0 < n)
    (ha : a ∈ Set.Icc (0 : ℝ) n) (hr : 0 < r) (hL : 0 ≤ L)
    (hD : 1 ≤ D) (hlower : c * r * θ ^ 2 ≤ log D)
    (hF : |F| ≤ L * r * θ ^ 2 * exp (0.995 * a * (2 * arcosh (sqrt D)) -
      0.999 * n * entropy (a / n))) :
    exp (-n * log D) * |F| ≤
      L * exp (-0.004 * n * entropy (a / n)) *
        (r * θ ^ 2 * exp (-(0.005 * c) * n * r * θ ^ 2)) := by
  have hpow : (-n * log D) + (0.995 * a * (2 * arcosh (sqrt D)) -
      0.999 * n * entropy (a / n)) ≤
      -0.004 * n * entropy (a / n) + -(0.005 * c) * n * r * θ ^ 2 := by
    linarith only [entropy_reserve hn ha hD, mul_le_mul_of_nonneg_left hlower hn.le]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (exp_pos _).le
    _ = L * r * θ ^ 2 * exp ((-n * log D) + (0.995 * a * (2 * arcosh (sqrt D)) -
          0.999 * n * entropy (a / n))) := by rw [exp_add]; ring
    _ ≤ L * r * θ ^ 2 * exp (-0.004 * n * entropy (a / n) +
          -(0.005 * c) * n * r * θ ^ 2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hpow) (by positivity)
    _ = _ := by rw [exp_add]; ring

/-- The comparison only needs a lower bound on `log D` on the integration
interval. The constant is independent of the radius, scale and order. -/
theorem angular_remainder_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n a r L : ℝ} {D f : ℝ → ℝ}, 0 < n →
      a ∈ Set.Icc (0 : ℝ) n → 0 < r → 0 ≤ L → Continuous D → Continuous f →
      (∀ θ ∈ Set.Icc (-π) π, 1 ≤ D θ) →
      (∀ θ ∈ Set.Icc (-π) π, c * r * θ ^ 2 ≤ log (D θ)) →
      (∀ θ ∈ Set.Icc (-π) π, |f θ| ≤ L * r * θ ^ 2 *
        exp (0.995 * a * (2 * arcosh (sqrt (D θ))) - 0.999 * n * entropy (a / n))) →
      sqrt (n * r) * (∫ θ in -π..π, exp (-n * log (D θ)) * |f θ|) ≤
        C / n * L * exp (-0.004 * n * entropy (a / n)) := by
  obtain ⟨C, hC, hgauss⟩ := angular_gaussian_bound (show 0 < 0.005 * c by positivity)
  refine ⟨C, hC, ?_⟩
  intro n a r L D f hn ha hr hL hD hf h1 hlower hTaylor
  have hπ := neg_le_self pi_pos.le
  have hlog : ContinuousOn (fun θ ↦ log (D θ)) (Set.Icc (-π) π) :=
    hD.continuousOn.log fun θ hθ ↦ (zero_lt_one.trans_le (h1 θ hθ)).ne'
  have hint : ContinuousOn (fun θ ↦ exp (-n * log (D θ)) * |f θ|) (Set.Icc (-π) π) :=
    ((continuousOn_const (c := -n)).mul hlog).rexp.mul hf.abs.continuousOn
  let A := L * exp (-0.004 * n * entropy (a / n))
  let g (θ : ℝ) := r * θ ^ 2 * exp (-(0.005 * c) * n * r * θ ^ 2)
  have hg : Continuous (fun θ ↦ A * g θ) := by unfold g; fun_prop
  calc
    _ ≤ sqrt (n * r) * (∫ θ in -π..π, A * g θ) := by
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      apply intervalIntegral.integral_mono_on hπ
        (hint.intervalIntegrable_of_Icc hπ) (hg.intervalIntegrable _ _)
      exact fun θ hθ ↦ angular_majorant hn ha hr hL (h1 θ hθ) (hlower θ hθ) (hTaylor θ hθ)
    _ = A * (sqrt (n * r) * (∫ θ in -π..π, g θ)) := by
      rw [intervalIntegral.integral_const_mul, mul_left_comm]
    _ ≤ A * (C / n) := mul_le_mul_of_nonneg_left (hgauss n r hn hr)
      (mul_nonneg hL (exp_pos _).le)
    _ = _ := by unfold A; ring

/-- In the coefficient problem the disk ratio satisfies the required lower
bound with `c = 1/100`, uniformly up to radius `3/4`. -/
theorem disk_remainder_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n a r L : ℝ} {f : ℝ → ℝ}, 0 < n →
      a ∈ Set.Icc (0 : ℝ) n → 0 < r → r ≤ 3 / 4 → 0 ≤ L → Continuous f →
      (∀ θ ∈ Set.Icc (-π) π, |f θ| ≤ L * r * θ ^ 2 *
        exp (0.995 * a * (2 * arcosh (sqrt (diskRatio r θ))) - 0.999 * n * entropy (a / n))) →
      sqrt (n * r) * (∫ θ in -π..π, exp (-n * log (diskRatio r θ)) * |f θ|) ≤
        C / n * L * exp (-0.004 * n * entropy (a / n)) := by
  obtain ⟨C, hC, h⟩ := angular_remainder_bound (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨C, hC, ?_⟩
  intro n a r L f hn ha hr hr' hL hf
  exact h hn ha hr hL (continuous_diskRatio r) hf
    (fun θ _ ↦ one_le_diskRatio hr.le (by linarith) θ)
    (fun _ hθ ↦ log_diskRatio_lower hr.le hr' (abs_le.mpr hθ))

end Magnetization
