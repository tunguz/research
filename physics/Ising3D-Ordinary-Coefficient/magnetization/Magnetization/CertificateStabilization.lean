import Magnetization.CertificateCubicDisk
import Ising.PaperII.Moments.Tori.Lattice

/-! # Coefficientwise convergence along plus cubes

Fix an activity order j. In the interior every rooted j-th coefficient is
exactly the one in the infinite lattice. The remaining coefficients range
over a finite set of local patterns. We use the averaging theorem of Li, Li,
Qi and Sun with each temperature coefficient as the observable.
-/

noncomputable section
namespace Magnetization.Certificate

open Ising3D Polynomial Filter Topology
open scoped PowerSeries

/-- The finite frequency as a polynomial in the temperature variable. -/
def plusPolynomial (A : Finset Site) (j : ℕ) : ℚ[X] :=
  (A.card : ℚ)⁻¹ • (IsingGalois.logDerivCoeff (Inner.boxQ A) j).map (Int.castRingHom ℚ)

theorem plusPolynomial_eval (A : Finset Site) (j : ℕ) (Y : ℂ) :
    aeval Y (plusPolynomial A j) = frequency A j Y := by
  rw [plusPolynomial, map_smul, Rat.smul_def, aeval_def, eval₂_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _,
    frequency, activity, Outer.logDerivCoeff_map _ _ (Inner.boxQ_coeff_zero A),
    coe_eval₂RingHom, div_eq_mul_inv]
  push_cast
  rw [mul_comm]

/-- Euler differentiation marks one occupied site. -/
lemma box_log_coeff (A : Finset Site) (j : ℕ) :
    IsingGalois.logDerivCoeff (Inner.boxQ A) j =
      ∑ x ∈ A, PowerSeries.coeff j (exAH_rootedRatio A x) := by
  change IsingGalois.logDerivCoeff (exAH_QV A) j = _
  rw [IsingGalois.logDerivCoeff, ← map_sum]
  congr 1
  simp only [exAH_rootedRatio]
  rw [← Finset.sum_mul]
  congr 1
  rw [exAH_QV_eq_cgen, exAH_X_mul_derivative_gen,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  rfl

/-- Any observable on the integer rooted polynomials stabilizes on average. -/
theorem plus_average (j : ℕ) (f : ℤ[X] → ℝ) :
    Tendsto (fun L : ℕ ↦ (∑ o ∈ lowT_cube L,
      f (PowerSeries.coeff j (exAH_rootedRatio (lowT_cube L) o))) / (L : ℝ) ^ 3)
      atTop (𝓝 (f (exAH_rho j))) := by
  let w := fun A ↦ |f (PowerSeries.coeff j (exAH_rootedRatio A 0))|
  apply exAH_tendsto_avg (j - 1)
    (fun L o ↦ f (PowerSeries.coeff j (exAH_rootedRatio (lowT_cube L) o)))
    _ (∑ A ∈ (exAH_ball 0 (j - 1)).powerset, w A)
  · intro L o ho
    rw [exAH_rootedRatio_coeff_eq_rho _ o j (exAH_ball_subset_cube _ L o ho)]
  · intro L o ho
    obtain ⟨A, hA, he⟩ := exAH_rootedRatio_coeff_mem (lowT_cube L) o j ho
    rw [he]
    exact Finset.single_le_sum (f := w) (fun _ _ ↦ abs_nonneg _) hA

/-- Coefficientwise stabilization of the normalized plus polynomial. -/
theorem plus_coefficient_limit {j : ℕ} (hj : 0 < j) (k : ℕ) :
    Tendsto (fun L : ℕ ↦ (((plusPolynomial (lowT_cube L) j).coeff k : ℚ) : ℝ))
      atTop (𝓝 (((-exAE_q j).coeff k : ℤ) : ℝ)) := by
  have ht := plus_average j (fun p ↦ (p.coeff k : ℝ))
  rw [exAH_rho_eq j hj] at ht
  refine ht.congr (fun L ↦ ?_)
  rw [plusPolynomial, smul_eq_C_mul, coeff_C_mul, coeff_map, box_log_coeff, finsetSum_coeff]
  simp [lowT_cube, card_box, div_eq_mul_inv, mul_comm, pow_succ]

/-- The same average permits complex observables. -/
theorem plus_average_complex (j : ℕ) (f : ℤ[X] → ℂ) :
    Tendsto (fun L : ℕ ↦ (∑ o ∈ lowT_cube L,
      f (PowerSeries.coeff j (exAH_rootedRatio (lowT_cube L) o))) / (L : ℂ) ^ 3)
      atTop (𝓝 (f (exAH_rho j))) := by
  have hr := tendsto_ofReal_iff.mpr (plus_average j (fun p ↦ (f p).re))
  have hi := tendsto_ofReal_iff.mpr (plus_average j (fun p ↦ (f p).im))
  have ht := hr.add (hi.mul_const Complex.I)
  rw [Complex.re_add_im] at ht
  refine ht.congr (fun L ↦ ?_)
  push_cast
  rw [div_mul_eq_mul_div, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp only [Complex.re_add_im]

/-- Fixed-order convergence holds at every complex temperature. -/
theorem plus_eval_limit {j : ℕ} (hj : 0 < j) (Y : ℂ) :
    Tendsto (fun L : ℕ ↦ frequency (lowT_cube L) j Y)
      atTop (𝓝 (-(exAE_q j).eval₂ (Int.castRingHom ℂ) Y)) := by
  have ht := plus_average_complex j (eval₂RingHom (Int.castRingHom ℂ) Y)
  rw [exAH_rho_eq j hj, map_neg, coe_eval₂RingHom] at ht
  refine ht.congr (fun L ↦ ?_)
  rw [frequency, activity, Outer.logDerivCoeff_map _ _ (Inner.boxQ_coeff_zero _),
    box_log_coeff, map_sum]
  simp [lowT_cube, card_box, pow_succ]

/-- Passage of the finite-volume bound to the thermodynamic polynomial.
The LLQS polynomial has the opposite sign to the activity frequency. -/
theorem q_growth {j : ℕ} (hj : 0 < j) {Y : ℂ} (hY : ‖Y‖ < 1) :
    ‖(exAE_q j).eval₂ (Int.castRingHom ℂ) Y‖ ≤ Real.exp (0.99 * j * diskGrowth Y) := by
  have ht := (plus_eval_limit hj Y).norm
  rw [norm_neg] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
  have hA : (lowT_cube L).Nonempty := by
    rw [← Finset.card_pos, lowT_cube, card_box]
    positivity
  exact (cubic_disk hA hY).1 j hj

end Magnetization.Certificate
