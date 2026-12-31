import Ising.PaperII.MagneticField.Response.Circle
import Ising.PaperII.MagneticField.Response.Response
import Ising.PaperII.Moments.Thermodynamics.Measure
import Ising.PaperII.Results.Definitions.Identification
import Ising.Shared.Pressure.LeeYang.CircleMoments

/-!
# Empirical Lee–Yang measures on the circle

The multiset of torus zeros counts multiplicities. View its normalized
counting measure as a probability on the full circle. Its cosine moments
are the negatives of the normalized logarithmic derivative coefficients.
The LLQS convergence of zero averages gives weak convergence in the
topology of probability measures, before folding the circle.
-/

open MeasureTheory Filter Topology Ising3D Polynomial IsingGalois
open scoped ENNReal

noncomputable section
namespace Magnetization

private theorem dirac_mass_circle (s : Multiset Circle) :
    (s.map Measure.dirac).sum Set.univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih, add_comm]

/-- The empirical probability of the root angles, with volume `L³`.
For ferromagnetic couplings these points of the circle are the zeros
themselves, as expressed by `torusRootMeasure_integral`. -/
def torusRootMeasure (L : ℕ) [NeZero L] (K : ℝ) : ProbabilityMeasure Circle :=
  ⟨((L : ℝ≥0∞) ^ 3)⁻¹ •
    (((exAH_zeros L K).map fun z ↦ Circle.exp z.arg).map Measure.dirac).sum, by
    constructor
    rw [_root_.smul_apply, dirac_mass_circle, Multiset.card_map, exAH_zeros_card,
      smul_eq_mul]
    push_cast
    exact ENNReal.inv_mul_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne L)))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top L))⟩

private theorem dirac_integral_circle {𝕜 : Type*} [RCLike 𝕜] (s : Multiset Circle)
    (f : Circle → 𝕜) :
    Integrable f (s.map Measure.dirac).sum ∧
    ∫ w, f w ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have hw : Integrable f (Measure.dirac w) := integrable_dirac (by simp)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨hw.add_measure ih.1, by rw [integral_add_measure hw ih.1, integral_dirac, ih.2]⟩

/-- Integration against the empirical probability is averaging over
the actual roots of the torus activity polynomial. -/
theorem torusRootMeasure_integral (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K)
    {𝕜 : Type*} [RCLike 𝕜] (f : ℂ → 𝕜) :
    ∫ z : Circle, f (z : ℂ) ∂(torusRootMeasure L K : Measure Circle) =
      ((exAH_zeros L K).map f).sum / (L : 𝕜) ^ 3 := by
  simp only [torusRootMeasure, ProbabilityMeasure.coe_mk, integral_smul_measure,
    (dirac_integral_circle _ _).2, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, RCLike.real_smul_eq_coe_mul]
  simp only [Multiset.map_map, Function.comp_def, Circle.coe_exp]
  rw [div_eq_inv_mul]
  push_cast
  congr 2
  exact Multiset.map_congr rfl fun z hz ↦ congrArg f
    (p2H_exp_arg z (exAH_zeros_norm L K hK z hz))

private theorem map_inv_dirac_circle (s : Multiset Circle) :
    (s.map Measure.dirac).sum.map (fun z ↦ z⁻¹) =
    (s.map (fun z ↦ Measure.dirac z⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Measure.map_add _ _ measurable_inv,
      Measure.map_dirac, ih]

/-- Conjugate pairs give reflection symmetry of the empirical law. -/
theorem torusRootMeasure_inv (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    (torusRootMeasure L K : Measure Circle).map (fun z ↦ z⁻¹) = torusRootMeasure L K := by
  simp only [torusRootMeasure, ProbabilityMeasure.coe_mk, Measure.map_smul _
    measurable_inv.aemeasurable, map_inv_dirac_circle]
  simp only [Multiset.map_map]
  conv_rhs => rw [← exAH_zeros_conj L K, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun z hz ↦ ?_
  simp only [Function.comp_def]
  apply congrArg Measure.dirac
  apply Subtype.ext
  have hz1 := exAH_zeros_norm L K hK z hz
  rw [Circle.coe_inv_eq_conj, Circle.coe_exp, Circle.coe_exp, p2H_exp_arg z hz1,
    p2H_exp_arg _ (by simpa using hz1)]

/-- The finite cosine identity in equation (root), with `H_m/V = u_m`. -/
theorem torusRootMeasure_cos (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K)
    (m : ℕ) (hm : 1 ≤ m) :
    p2H_HR L K m / (L : ℝ) ^ 3 =
      -∫ z : Circle, Real.cos (m * (z : ℂ).arg) ∂(torusRootMeasure L K : Measure Circle) := by
  rw [torusRootMeasure_integral L K hK (fun z ↦ Real.cos (m * z.arg)),
    (p2H_prho_cos L K hK 0 le_rfl zero_lt_one m hm).2, neg_div, neg_neg]

/-- At and above side `2m`, the empirical cosine moment is exactly
the public polynomial `G m` evaluated at `y`. -/
theorem torusRootMeasure_cos_stable {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    ∫ z : Circle, Real.cos (m * (z : ℂ).arg)
      ∂(torusRootMeasure L (couplingOf y) : Measure Circle) = aeval y (G m) := by
  apply neg_injective
  rw [ch_couplingOf_eq, ← torusRootMeasure_cos L _ (p2F_K_nonneg y hy) m hm,
    (p2H_HR_eq L _ m).2, exAH_torus_stab m L hm hL, p2F_y_K y hy.1, ch_G_eq m hm]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp

private theorem re_circle_pow_cos (z : Circle) (m : ℕ) :
    ((z : ℂ) ^ m).re = Real.cos (m * (z : ℂ).arg) := by
  simpa [mul_comm] using Complex.cpow_ofReal_re (z : ℂ) (m : ℝ)

/-- The same polynomial gives the infinite-volume cosine moment. -/
theorem bulkRootMeasure_cos {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ z : Circle, Real.cos (m * (z : ℂ).arg) ∂(exAG_mu (couplingOf y)) =
      aeval y (G m) := by
  simp_rw [← re_circle_pow_cos]
  rw [ch_couplingOf_eq, (exAG_mu_spec _ (p2F_K_nonneg y hy)).2.2 m hm,
    ← exAH_q_eval, p2F_y_K y hy.1, ch_G_eq m hm, exAH_aeval_map_int]

/-- Every Fourier coefficient, at either sign of frequency, agrees
exactly with its bulk value as soon as the side reaches twice the order. -/
theorem torusRootMeasure_fourier_stable {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (L : ℕ) [NeZero L] (k : ℤ) (hL : 2 * k.natAbs ≤ L) :
    ∫ z : Circle, (z : ℂ) ^ k ∂(torusRootMeasure L (couplingOf y) : Measure Circle) =
      ∫ z : Circle, (z : ℂ) ^ k ∂(exAG_mu (couplingOf y)) := by
  have hK : 0 ≤ couplingOf y := p2F_K_nonneg y hy
  rw [integral_coe_zpow_of_map_inv _ (torusRootMeasure_inv L _ hK),
    integral_coe_zpow_of_map_inv _ (exAG_mu_spec _ hK).2.1]
  rcases Nat.eq_zero_or_pos k.natAbs with h0 | hm
  · simp [h0]
  simp_rw [re_circle_pow_cos]
  rw [torusRootMeasure_cos_stable hy L _ hm hL, bulkRootMeasure_cos hy _ hm]

/-- Weak convergence to the same circle probability used for the
bulk Poisson convolution. The side `L + 1` ranges over all positive sizes. -/
theorem tendsto_torusRootMeasure (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun L : ℕ ↦ torusRootMeasure (L + 1) K) atTop
      (𝓝 (⟨exAG_mu K, (exAG_mu_spec K hK).1⟩ : ProbabilityMeasure Circle)) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr fun f ↦ ?_
  let φ : ℂ → ℂ := fun z ↦ f (Circle.exp z.arg)
  have he : (fun z : Circle ↦ φ (z : ℂ)) = f := by
    funext z
    exact congrArg f (Circle.exp_arg z)
  have hc : ContinuousOn φ (Metric.sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : Circle ↦ φ (z : ℂ))
    rw [he]
    exact f.continuous
  have ht := (p2H_circle_weak K hK φ hc).2
  rw [he] at ht
  exact ht.congr fun L ↦ by
    rw [← torusRootMeasure_integral (L+1) K hK φ, he]

end Magnetization
