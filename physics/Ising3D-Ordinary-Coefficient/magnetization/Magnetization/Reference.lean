import Ising.Shared.Foundations.Prelude

/-!
# The reference measure for the real row

The pushforward of the uniform phase under `θ ↦ cos²(θ/2)` is the same
arcsine law as the pushforward under `x ↦ sin² x` for `x` uniform on
`[0,π]`. We take the latter parametrization. The two integral identities
below account for the exact constant subtracted in the moment and in
the positive-field magnetization in Section 3.
-/

open Real MeasureTheory Set
noncomputable section
namespace Magnetization

/-- The arcsine probability law in the spectral variable `λ ∈ [0,1]`. -/
def reference : Measure ℝ :=
  ENNReal.ofReal (π⁻¹) • (volume.restrict (Ioc 0 π)).map (fun x : ℝ ↦ sin x ^ 2)

instance : IsProbabilityMeasure reference where
  measure_univ := by
    rw [reference, smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]

theorem reference_support : reference (Icc 0 1)ᶜ = 0 := by
  have hs : (fun x : ℝ ↦ sin x ^ 2) ⁻¹' (Icc 0 1)ᶜ = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx ⟨sq_nonneg _, sin_sq_le_one x⟩
  rw [reference, smul_apply, Measure.map_apply (by fun_prop) measurableSet_Icc.compl,
    hs, measure_empty, smul_zero]

theorem reference_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t, f t ∂reference) = π⁻¹ * ∫ x in (0 : ℝ)..π, f (sin x ^ 2) := by
  rw [reference, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (by fun_prop) hf.aestronglyMeasurable,
    intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Wallis's recurrence, in the central binomial normalization of the paper. -/
theorem reference_moment (n : ℕ) :
    (∫ x, x ^ n ∂reference) = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  rw [reference_integral (by fun_prop)]
  simp only [← pow_mul]
  induction n with
  | zero => simp [Real.pi_ne_zero]
  | succ n ih =>
    have hcb : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * n + 1) * Nat.centralBinom n := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.mul_succ, integral_sin_pow, sin_zero, sin_pi, zero_pow (by omega),
      zero_mul, zero_mul, sub_zero, zero_div, zero_add, mul_left_comm, ih]
    push_cast
    rw [pow_succ]
    field_simp
    linarith only [hcb]

private theorem kernel_den_pos {u : ℝ} (hu : 0 < u) (x : ℝ) :
    0 < cos x ^ 2 + u * sin x ^ 2 := by
  rcases (sq_nonneg (sin x)).eq_or_lt with h | h
  · rw [← h, mul_zero, add_zero]
    linarith [sin_sq_add_cos_sq x]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hu h)

/-- The angle of `cos x + i u sin x`, unwrapped on the entire interval. -/
private def phase (u x : ℝ) : ℝ :=
  x + arctan ((u - 1) * (sin x * cos x) / (cos x ^ 2 + u * sin x ^ 2))

private theorem phase_derivative {u : ℝ} (hu : 0 < u) (x : ℝ) :
    HasDerivAt (phase u) (u / (1 - sin x ^ 2 * (1 - u ^ 2))) x := by
  have hd := kernel_den_pos hu x
  have he := kernel_den_pos (pow_pos hu 2) x
  have hden : 0 < 1 - sin x ^ 2 * (1 - u ^ 2) := by
    nlinarith [sin_sq_add_cos_sq x]
  have hn := ((hasDerivAt_sin x).fun_mul (hasDerivAt_cos x)).const_mul (u - 1)
  have hq := ((hasDerivAt_cos x).fun_pow 2).fun_add
    (((hasDerivAt_sin x).fun_pow 2).const_mul u)
  have dh := (hasDerivAt_id' x).fun_add (hn.div hq hd.ne').arctan
  refine dh.congr_deriv ?_
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hsum : 0 < 1 + ((u - 1) * (sin x * cos x) / (cos x ^ 2 + u * sin x ^ 2)) ^ 2 :=
    by positivity
  field_simp
  ring_nf
  simp only [show cos x ^ 4 = (cos x ^ 2)^2 by ring, cos_sq']
  ring

/-- The normalized Poisson kernel has integral one under the reference law. -/
theorem reference_response {u : ℝ} (hu : 0 < u) (_hu1 : u < 1) :
    u * (∫ x, 1 / (1 - x * (1 - u ^ 2)) ∂reference) = 1 := by
  have hden : ∀ x : ℝ, 1 - sin x ^ 2 * (1 - u ^ 2) ≠ 0 := by
    intro x
    have := kernel_den_pos (pow_pos hu 2) x
    nlinarith [sin_sq_add_cos_sq x]
  have hint : (∫ x in (0 : ℝ)..π, u / (1 - sin x ^ 2 * (1 - u ^ 2))) = π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := phase u)
      (fun x _ ↦ phase_derivative hu x)
      ((continuous_const.div (by fun_prop) hden).intervalIntegrable _ _)]
    simp [phase]
  rw [reference_integral (by fun_prop), mul_left_comm, ← intervalIntegral.integral_const_mul]
  simp only [← mul_div_assoc, mul_one, hint, inv_mul_cancel₀ Real.pi_ne_zero]

/-- This parametrization recovers the normalized uniform phase average
of Section 3, with the Lee–Yang folding map `θ ↦ (1 + cos θ) / 2`. -/
theorem reference_angle {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t, f t ∂reference) = (2 * π)⁻¹ * ∫ θ in -π..π, f ((1 + cos θ) / 2) := by
  have hφ (x : ℝ) : (1 + cos (2 * x - π)) / 2 = sin x ^ 2 := by
    rw [cos_sub_pi, cos_two_mul_eq_one_sub]
    ring
  have h := intervalIntegral.integral_comp_mul_sub (a := 0) (b := π)
    (fun θ : ℝ ↦ f ((1 + cos θ) / 2)) (by norm_num : (2 : ℝ) ≠ 0) π
  simp only [hφ, mul_zero, zero_sub, show 2 * π - π = π by ring, smul_eq_mul] at h
  rw [reference_integral hf, h, mul_inv_rev, mul_assoc]
end Magnetization
