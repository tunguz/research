import Magnetization.Reference

/-!
# Uniform comparison of a real row with the field response

We work in the spectral variable `x = cos²(θ/2)`. The geometric sum gives the
needed pointwise comparison directly, including the endpoints. No Stirling or
angular estimates are required.
-/

open MeasureTheory

noncomputable section

namespace Magnetization

/-- The mass of the nth moment of the uniform angular component. -/
def rowMass (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

theorem rowMass_pos (n : ℕ) : 0 < rowMass n := by
  have := Nat.centralBinom_pos n
  unfold rowMass
  positivity

private theorem rowMass_step (n : ℕ) :
    rowMass (n + 1) = (2 * (n : ℝ) + 1) * rowMass n / (2 * (n + 1 : ℝ)) := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [rowMass, rowMass, pow_succ]
  field_simp
  linarith

private theorem rowMass_lower_sq {n : ℕ} (hn : 0 < n) : 1 / 4 ≤ (n : ℝ) * rowMass n ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [rowMass, show Nat.centralBinom 1 = 2 by decide]
  | succ n _ ih =>
    rw [Nat.cast_succ, rowMass_step]
    apply ih.trans
    field_simp
    nlinarith [sq_nonneg (rowMass n)]

/-- Elementary Wallis lower bound by monotonicity of `n c_n²`. -/
theorem rowMass_lower {n : ℕ} (hn : 0 < n) :
    1 / Real.sqrt n ≤ 2 * rowMass n := by
  have hm := rowMass_pos n
  rw [div_le_iff₀ (by positivity), ← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (by positivity),
    mul_pow, Real.sq_sqrt (by positivity)]
  linarith [rowMass_lower_sq hn]

theorem tanh_bounds {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    h / 2 ≤ Real.tanh h ∧ Real.tanh h ≤ h := by
  have hp : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos h)
  have ht := Real.tanh_lt_one h
  constructor
  · by_cases hb : Real.tanh h ≥ 1 / 2
    · linarith
    have hx := Real.artanh_le_sum_range_add hp.le ht 0
    simp only [Real.artanh_tanh, Finset.range_zero, Finset.sum_empty, zero_add, mul_zero,
      pow_one] at hx
    have hs : 1 / 2 ≤ 1 - Real.tanh h ^ 2 := by nlinarith
    have he := (le_div_iff₀ (by linarith : 0 < 1 - Real.tanh h ^ 2)).mp hx
    nlinarith
  · simpa [Real.artanh_tanh] using Real.sum_range_le_artanh hp.le ht 1

/-- A one-sided Fejér-type bound for powers on the unit interval. -/
theorem row_pow_decay {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    (n : ℝ) * x ^ n * (1 - x) ≤ 1 := by
  have hs : (n : ℝ) * x ^ n ≤ ∑ i ∈ Finset.range n, x ^ i := by
    calc
      _ = ∑ _i ∈ Finset.range n, x ^ n := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦
        pow_le_pow_of_le_one hx.1 hx.2 (Finset.mem_range.mp hi).le
  refine (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx.2)).trans ?_
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx.1 n)

/-- Pointwise comparison of the normalized moment kernel and the field kernel. -/
theorem row_kernel_bound {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    let u := Real.tanh (1 / Real.sqrt n)
    x ^ n / rowMass n ≤ 8 * u * (1 / (1 - x * (1 - u ^ 2))) := by
  let h : ℝ := 1 / Real.sqrt n
  let u := Real.tanh h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < h := by unfold h; positivity
  have hh1 : h ≤ 1 := by
    rw [show h = _ from rfl, div_le_iff₀ (by positivity), one_mul, Real.one_le_sqrt]
    exact_mod_cast hn
  have hm := rowMass_pos n
  obtain ⟨hul, huh⟩ := tanh_bounds hh hh1
  have hu : 0 < u := lt_of_lt_of_le (by positivity : 0 < h / 2) hul
  have hu1 : u < 1 := Real.tanh_lt_one h
  have hd : 0 < 1 - x * (1 - u ^ 2) := by
    nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sq_nonneg u)]
  have hn2 : h ^ 2 = 1 / n := by
    rw [show h = _ from rfl, div_pow, Real.sq_sqrt hn'.le, one_pow]
  have hp : x ^ n * (1 - x) ≤ h ^ 2 := by
    rw [hn2, le_div_iff₀ hn']
    linarith [row_pow_decay hx n]
  have ht : x ^ n * x * u ^ 2 ≤ h ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← pow_succ]
      exact pow_le_one₀ hx.1 hx.2)).trans (pow_le_pow_left₀ hu.le huh 2)
  have hc : h * h ≤ 2 * rowMass n * (2 * u) := by
    exact mul_le_mul (rowMass_lower hn) (by unfold u; linarith) hh.le (by positivity)
  change x ^ n / rowMass n ≤ 8 * u * (1 / (1 - x * (1 - u ^ 2)))
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hm hd]
  linarith


/-- Integrate the comparison against the nonnegative residual. Formulating
the hypothesis as a measure inequality avoids signed-measure subtraction. -/
theorem row_integral_bound {n : ℕ} (hn : 0 < n)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ} (hm : 0 ≤ m)
    (hs : μ (Set.Icc 0 1)ᶜ = 0)
    (hres : ENNReal.ofReal m • reference ≤ μ) :
    let u := Real.tanh (1 / Real.sqrt n)
    0 ≤ (∫ x, x ^ n ∂μ) / rowMass n - m ∧
    (∫ x, x ^ n ∂μ) / rowMass n - m ≤
      8 * (u * (∫ x, 1 / (1 - x * (1 - u ^ 2)) ∂μ) - m) := by
  let u := Real.tanh (1 / Real.sqrt n)
  have hu : 0 < u := by
    unfold u
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  have hτ : (∫ x, x ^ n ∂reference) = rowMass n := reference_moment n
  have ht := reference_response hu (Real.tanh_lt_one _)
  have hs' : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1 := ae_iff.mpr hs
  let f := fun x : ℝ ↦ x ^ n / rowMass n
  let g := fun x : ℝ ↦ 8 * u * (1 / (1 - x * (1 - u ^ 2)))
  have hf : Integrable f μ := by
    have hcf : Continuous f := (continuous_pow n).div_const _
    rw [← Measure.restrict_eq_self_of_ae_mem hs']
    exact hcf.continuousOn.integrableOn_compact isCompact_Icc
  have hg : Integrable g μ := by
    have hcg : ContinuousOn g (Set.Icc 0 1) := by
      refine continuousOn_const.mul (continuousOn_const.div
        (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) ?_)
      intro x hx
      change 1 - x * (1 - u ^ 2) ≠ 0
      have hu1 : u < 1 := Real.tanh_lt_one _
      exact ne_of_gt (by nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sq_nonneg u)])
    rw [← Measure.restrict_eq_self_of_ae_mem hs']
    exact hcg.integrableOn_compact isCompact_Icc
  have hp : 0 ≤ᵐ[μ] f := by
    filter_upwards [hs'] with x hx
    exact div_nonneg (pow_nonneg hx.1 n) (rowMass_pos n).le
  have hd : 0 ≤ᵐ[μ] (g - f) := by
    filter_upwards [hs'] with x hx
    exact sub_nonneg.mpr (row_kernel_bound hn hx)
  have ht0 : (∫ x, f x ∂reference) = 1 := by
    unfold f
    rw [integral_div, hτ, div_self (rowMass_pos n).ne']
  have ht1 : (∫ x, g x ∂reference) = 8 := by
    unfold g
    rw [integral_const_mul, mul_assoc, ht, mul_one]
  have hlow := integral_mono_measure hres hp hf
  have hupp := integral_mono_measure hres hd (hg.sub hf)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul, ht0, mul_one] at hlow
  rw [integral_sub' (hg.mono_measure hres) (hf.mono_measure hres),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hm, ht0, ht1,
    smul_eq_mul, smul_eq_mul, integral_sub' hg hf] at hupp
  unfold g f at hupp
  unfold f at hlow
  rw [integral_const_mul, integral_div] at hupp
  rw [integral_div] at hlow
  exact ⟨sub_nonneg.mpr hlow, by dsimp [u] at hupp ⊢; linarith⟩

end Magnetization
