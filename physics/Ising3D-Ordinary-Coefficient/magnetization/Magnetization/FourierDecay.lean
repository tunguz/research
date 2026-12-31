import Magnetization.FourierDenom
import Magnetization.FourierDecayCosh
import Magnetization.FourierDecayCoeff
import Magnetization.FourierDecayRadial

/-!
# Inverse-distance decay of the cubic Green function

Integrate first along a coordinate where the displacement has largest
absolute value. The one-dimensional coefficient leaves an exponential
kernel with an integrable singularity in the two transverse directions.
-/

noncomputable section

namespace Magnetization.Fourier

open MeasureTheory Set Real

private def square : Set (Fin 2 → ℝ) := Icc (fun _ => -π) (fun _ => π)

private def slice (x : Site) (i : Fin 3) (y : Fin 2 → ℝ) : ℂ :=
  ∫ t in Ioc (-π) π, integrand x (i.insertNth (α := fun _ => ℝ) t y)

/-- Fubini with the coordinate `i` integrated first. -/
private theorem split_zone (x : Site) (i : Fin 3) (hx : IntegrableOn (integrand x) zone) :
    (∫ k in zone, integrand x k) = ∫ y in square, slice x i y := by
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ Momentum :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm _
  have hzone : e ⁻¹' zone = Icc (-π) π ×ˢ square :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  rw [← he.integrableOn_comp_preimage e.measurableEmbedding, hzone,
    IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hx
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding, hzone, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod_symm (fun p => integrand x (e p)) hx, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rfl

private theorem maximal_coord (x : Site) : ∃ i, ((x i).natAbs : ℝ) = ‖x‖ := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => ‖x i‖) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have h : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (x i))).mpr fun j => hi j (Finset.mem_univ _))
  rw [← h, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

/-- The factor `exp (c * π)` allows a uniform estimate even for `d = 0`. -/
private theorem exp_bound {a c d r : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hr : 0 < r) (hrπ : r ≤ π) (ha : c * r ≤ a) :
    2 * π * (exp (-d * a) / (2 * sinh a)) ≤
      (π * exp (c * π) / c) * (exp (-(c * (1 + d)) * r) / r) := by
  have hp : 0 < c * r := mul_pos hc hr
  have hs : c * r ≤ sinh a := ha.trans (self_le_sinh_iff.mpr (hp.le.trans ha))
  have he : exp (-d * a) ≤ exp (c * π) * exp (-(c * (1 + d)) * r) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left ha hd, mul_le_mul_of_nonneg_left hrπ hc.le]
  calc
    _ ≤ 2 * π * ((exp (c * π) * exp (-(c * (1 + d)) * r)) / (2 * (c * r))) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) he (by positivity) (by linarith)) (by positivity)
    _ = _ := by ring

/-- The other two coordinates contribute only a phase of norm one. -/
private theorem norm_slice (x : Site) (i : Fin 3) (y : Fin 2 → ℝ) {a : ℝ}
    (ha : 0 < a) (he : cosh a = 1 + (1 - cos (y 0)) + (1 - cos (y 1))) :
    ‖slice x i y‖ = 2 * π * (exp (-(x i).natAbs * a) / (2 * sinh a)) := by
  let s := ∑ j, y j * (x (i.succAbove j) : ℝ)
  have factor (t : ℝ) : integrand x (i.insertNth (α := fun _ => ℝ) t y) =
      Complex.exp (Complex.I * (↑(t * (x i : ℝ)) : ℂ)) /
        ((2 * (cosh a - cos t) : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) := by
    have hs : symbol (i.insertNth (α := fun _ => ℝ) t y) = 2 * (cosh a - cos t) := by
      rw [symbol, i.sum_univ_succAbove _, Fin.sum_univ_two, he]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    rw [integrand, hs, i.sum_univ_succAbove _]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Complex.ofReal_add,
      mul_add, Complex.exp_add, div_mul_eq_mul_div]
    rfl
  unfold slice
  simp_rw [factor]
  have hsa := sinh_pos_iff.mpr ha
  rw [integral_mul_const, green_coeff a ha, norm_mul, Complex.norm_exp_I_mul_ofReal,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The Green function of the cubic lattice has inverse-distance decay. -/
theorem D_decay : ∃ C : ℝ, 0 < C ∧ ∀ x : Site, ‖D x‖ ≤ C / (1 + ‖x‖) := by
  obtain ⟨c, hc, hcosh⟩ := green_cosh
  let A := π * exp (c * π) / c
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * (8 / c) / (2 * π)^3, by positivity, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := maximal_coord x
  let b := c * (1 + ‖x‖)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨hint, hrad⟩ := green_radial b hb
  have hbound : ∀ᵐ y ∂volume.restrict square,
      ‖slice x i y‖ ≤ A * (exp (-b * ‖y‖) / ‖y‖) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet square from measurableSet_Icc),
      Measure.ae_ne _ 0] with y hy hy0
    have hr : ‖y‖ ≤ π := by
      rw [pi_norm_le_iff_of_nonempty]
      exact fun j => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hy.1 j, hy.2 j⟩
    obtain ⟨a, ha, he, hac⟩ := hcosh y hr hy0
    rw [norm_slice x i y ha he, hi]
    exact exp_bound hc (norm_nonneg x) (norm_pos_iff.mpr hy0) hr hac
  have hmain : ‖∫ k in zone, integrand x k‖ ≤ A * (8 / b) := by
    rw [split_zone x i (integrand_integrableOn x)]
    refine (norm_integral_le_of_norm_le (hint.const_mul A).integrableOn hbound).trans ?_
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hA.le
    refine (setIntegral_le_integral hint ?_).trans hrad
    exact Filter.Eventually.of_forall (fun y => by simp only [Pi.zero_apply]; positivity)
  rw [D, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine (div_le_div_of_nonneg_right hmain (by positivity)).trans_eq ?_
  unfold b
  rw [div_mul_eq_div_div, ← mul_div_assoc, div_right_comm]

end Magnetization.Fourier
