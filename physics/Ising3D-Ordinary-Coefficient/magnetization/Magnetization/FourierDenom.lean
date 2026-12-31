import Magnetization.FourierDenomRadial

/-!
# The three-dimensional lattice Laplacian on the Brillouin zone

Jordan's inequality on a coordinate of maximal absolute value gives the
quadratic lower bound in the sup norm. The phase has modulus one, so the
same inverse-square majorant works for every lattice displacement.
-/

noncomputable section
namespace Magnetization.Fourier

open MeasureTheory Real

theorem symbol_continuous : Continuous symbol := by
  unfold symbol
  fun_prop

theorem symbol_nonneg (k : Momentum) : 0 ≤ symbol k :=
  mul_nonneg zero_le_two
    (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one (k i)))

@[simp] theorem symbol_zero : symbol 0 = 0 := by simp [symbol]

theorem symbol_lower {k : Momentum} (hk : k ∈ zone) :
    4 / Real.pi ^ 2 * ‖k‖ ^ 2 ≤ symbol k := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖k i‖)
    Finset.univ_nonempty
  have hnorm : ‖k‖ = ‖k i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonempty k).mpr fun j => hmax j (Finset.mem_univ j))
    (norm_le_pi_norm k i)
  have hcos := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hk.1 i, hk.2 i⟩)
  rw [hnorm, Real.norm_eq_abs, sq_abs, symbol]
  calc
    _ ≤ 2 * (1 - Real.cos (k i)) := by
      simp only [div_eq_mul_inv] at hcos ⊢
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => sub_nonneg.mpr (Real.cos_le_one (k j))) hi) zero_le_two

theorem symbol_pos {k : Momentum} (hk : k ∈ zone) (hne : k ≠ 0) : 0 < symbol k :=
  lt_of_lt_of_le (by have := norm_pos_iff.mpr hne; positivity) (symbol_lower hk)

theorem inv_symbol_le {k : Momentum} (hk : k ∈ zone) :
    (symbol k)⁻¹ ≤ Real.pi ^ 2 / 4 * (‖k‖ ^ 2)⁻¹ := by
  by_cases hne : k = 0
  · simp [hne]
  have hnorm := norm_pos_iff.mpr hne
  rw [← inv_div, ← mul_inv]
  exact inv_anti₀ (by positivity) (symbol_lower hk)

/-- Absolute values erase the lattice phase, including at the omitted zero mode. -/
theorem norm_integrand (x : Site) (k : Momentum) : ‖integrand x k‖ = (symbol k)⁻¹ := by
  rw [integrand, norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (symbol_nonneg k), one_div]

theorem norm_integrand_le (x : Site) {k : Momentum} (hk : k ∈ zone) :
    ‖integrand x k‖ ≤ Real.pi ^ 2 / 4 * (‖k‖ ^ 2)⁻¹ :=
  (norm_integrand x k).trans_le (inv_symbol_le hk)

private theorem phase_continuous (x : Site) :
    Continuous (fun k : Momentum =>
      Complex.exp (Complex.I * (↑(∑ i, k i * (x i : ℝ)) : ℂ))) := by
  fun_prop

theorem integrand_measurable (x : Site) : Measurable (integrand x) :=
  (phase_continuous x).measurable.div
    (Complex.continuous_ofReal.comp symbol_continuous).measurable

theorem integrand_continuousAt (x : Site) {k : Momentum} (hk : k ∈ zone) (hne : k ≠ 0) :
    ContinuousAt (integrand x) k :=
  (phase_continuous x).continuousAt.div
    (Complex.continuous_ofReal.comp symbol_continuous).continuousAt
    (Complex.ofReal_ne_zero.mpr (symbol_pos hk hne).ne')

private theorem closedBall_ae_ball (r : ℝ) :
    Metric.closedBall (0 : Momentum) r =ᵐ[volume] Metric.ball 0 r := by
  rw [ae_eq_set, Metric.closedBall_sdiff_ball, Measure.addHaar_sphere,
    Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  exact ⟨rfl, rfl⟩

theorem inv_sq_integrableOn_closedBall (r : ℝ) :
    IntegrableOn (fun k => (‖k‖ ^ 2)⁻¹) (Metric.closedBall (0 : Momentum) r) := by
  rw [IntegrableOn, Measure.restrict_congr_set (closedBall_ae_ball r)]
  exact inv_sq_integrableOn_ball r

theorem integral_inv_sq_closedBall {r : ℝ} (hr : 0 ≤ r) :
    (∫ k in Metric.closedBall (0 : Momentum) r, (‖k‖ ^ 2)⁻¹) = 24 * r := by
  rw [setIntegral_congr_set (closedBall_ae_ball r), integral_inv_sq_ball hr]

theorem inv_sq_integrableOn : IntegrableOn (fun k => (‖k‖ ^ 2)⁻¹) zone := by
  apply (inv_sq_integrableOn_closedBall Real.pi).mono_set
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hk.1 i, hk.2 i⟩

theorem integrand_integrableOn (x : Site) : IntegrableOn (integrand x) zone := by
  refine Integrable.mono' (inv_sq_integrableOn.const_mul (Real.pi ^ 2 / 4))
    (integrand_measurable x).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict (show MeasurableSet zone from measurableSet_Icc)]
    with k hk using norm_integrand_le x hk

theorem inv_symbol_integrableOn : IntegrableOn (fun k => (symbol k)⁻¹) zone := by
  simpa only [IntegrableOn, norm_integrand] using (integrand_integrableOn 0).norm

/-- The Fourier mass removed by a cutoff at radius `r` is uniformly small in `x`. -/
theorem integral_norm_integrand_near_zero (x : Site) {r : ℝ} (hr : 0 ≤ r) :
    (∫ k in zone ∩ Metric.closedBall 0 r, ‖integrand x k‖) ≤ 6 * Real.pi ^ 2 * r := by
  have hs : MeasurableSet (zone ∩ Metric.closedBall 0 r) :=
    measurableSet_Icc.inter measurableSet_closedBall
  have hfi : IntegrableOn (fun k => ‖integrand x k‖) (zone ∩ Metric.closedBall 0 r) :=
    ((integrand_integrableOn x).mono_set Set.inter_subset_left).norm
  have hgi : IntegrableOn (fun k => Real.pi ^ 2 / 4 * (‖k‖ ^ 2)⁻¹)
      (Metric.closedBall (0 : Momentum) r) :=
    (inv_sq_integrableOn_closedBall r).const_mul _
  calc
    _ ≤ ∫ k in zone ∩ Metric.closedBall 0 r, Real.pi ^ 2 / 4 * (‖k‖ ^ 2)⁻¹ :=
      setIntegral_mono_on hfi (hgi.mono_set Set.inter_subset_right) hs
        (fun _ hk => norm_integrand_le x hk.1)
    _ ≤ ∫ k in Metric.closedBall (0 : Momentum) r, Real.pi ^ 2 / 4 * (‖k‖ ^ 2)⁻¹ :=
      setIntegral_mono_set hgi (Filter.Eventually.of_forall fun k => by
        change (0 : ℝ) ≤ Real.pi ^ 2 / 4 * (‖k‖ ^ 2)⁻¹
        positivity) (Filter.Eventually.of_forall fun _ hk => hk.2)
    _ = _ := by
      rw [integral_const_mul, integral_inv_sq_closedBall hr]
      ring

end Magnetization.Fourier
