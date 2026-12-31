import Ising.PaperII.Moments.Tori.Definitions
import Magnetization.CertificateVolume
import Magnetization.CertificateCubic
import Magnetization.CertificateQuotient

/-!
# Root coefficients in the inner disk

The numerator of the occupied-site fraction is the difference between the
volume polynomial and its single-site deletion. We evaluate the formal
quotient at the complex temperature before applying Cauchy's estimate.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Ising3D Polynomial Finset
open scoped PowerSeries

/-- The LLQS finite-volume polynomial with plus exterior. -/
abbrev boxQ := exAH_QV

/-- Its restriction to occupied configurations at the root. -/
abbrev rootQ := exAH_QVo

def localCoeff (A : Finset Site) (x : Site) (j : ℕ) : ℤ[X] :=
  PowerSeries.coeff j ((rootQ A x : (ℤ[X])⟦X⟧) *
    PowerSeries.invOfUnit (boxQ A : (ℤ[X])⟦X⟧) 1)

theorem boxQ_coeff_zero (A : Finset Site) : (boxQ A).coeff 0 = 1 := by
  rw [boxQ, exAH_QV, finsetSum_coeff, sum_eq_single ∅]
  · simp
  · intro S _ hS
    exact coeff_monomial_of_ne _ (Ne.symm (mt card_eq_zero.mp hS))
  · simp

theorem rootQ_eq_sub (A : Finset Site) (x : Site) :
    rootQ A x = boxQ A - boxQ (A.erase x) := by
  have hpart : A.powerset.filter (fun T ↦ x ∉ T) = (A.erase x).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_erase]
  rw [eq_sub_iff_add_eq, rootQ, boxQ, exAH_QVo, exAH_QV, exAH_QV, ← hpart]
  exact sum_filter_add_sum_filter_not _ (fun T ↦ x ∈ T) _

theorem boxQ_eval (A : Finset Site) (z Y : ℂ) :
    ((boxQ A).map (eval₂RingHom (Int.castRingHom ℂ) Y)).eval z = volumeQ cubic z Y A := by
  rw [boxQ, exAH_QV, Polynomial.map_sum, eval_finsetSum, volumeQ]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [map_monomial, eval_monomial, coe_eval₂RingHom, eval₂_pow, eval₂_X, cubic_edges, mul_comm]

/-- Formal division commutes with specialization because the constant
coefficient of the denominator stays equal to one. -/
theorem localCoeff_map (A : Finset Site) (x : Site) (j : ℕ) (f : ℤ[X] →+* ℂ) :
    f (localCoeff A x j) =
      PowerSeries.coeff j (((rootQ A x).map f : ℂ⟦X⟧) *
        PowerSeries.invOfUnit ((boxQ A).map f : ℂ⟦X⟧) 1) := by
  have hi : PowerSeries.map f (PowerSeries.invOfUnit (boxQ A : (ℤ[X])⟦X⟧) 1) =
      PowerSeries.invOfUnit ((boxQ A).map f : ℂ⟦X⟧) 1 := by
    refine left_inv_eq_right_inv ?_ (PowerSeries.mul_invOfUnit _ _ ?_)
    · rw [polynomial_map_coe, ← _root_.map_mul, PowerSeries.invOfUnit_mul _ _ (boxQ_coeff_zero A),
        map_one]
    · rw [constantCoeff_coe, coeff_map, boxQ_coeff_zero, map_one, Units.val_one]
  rw [localCoeff, ← PowerSeries.coeff_map, _root_.map_mul (PowerSeries.map f), hi, ← polynomial_map_coe]

private lemma occupied_bound {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ‖u / v - 1‖ ≤ δ) : ‖(u - v) / u‖ ≤ 1 := by
  rw [div_sub_one hv, norm_div, div_le_iff₀ (norm_pos_iff.mpr hv), δ] at h
  have htri := norm_sub_norm_le v u
  rw [norm_sub_rev] at htri
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hu), one_mul]
  linarith only [h, htri, norm_nonneg u]

/-- Each coefficient of the pinned-site quotient satisfies the inner
estimate of §5, conditional on the cubic cluster bounds. -/
theorem root_bound (hgraph : ∀ A : Finset Site, ∀ x ∈ A, ClusterEstimates cubic A x)
    {Y : ℂ} (hY : ‖Y‖ ≤ R) (A : Finset Site) {x : Site} (hx : x ∈ A) (j : ℕ) :
    ‖Polynomial.eval₂ (Int.castRingHom ℂ) Y (localCoeff A x j)‖ ≤ Real.exp (j * F) := by
  rw [← coe_eval₂RingHom, localCoeff_map,
    show Real.exp (j * F) = 1 / Real.exp (-F) ^ j by
      rw [Real.exp_natCast_mul, Real.exp_neg, inv_pow, one_div, inv_inv]]
  refine quotient_coeff_bound (Real.exp_pos _) zero_le_one
    (by rw [coeff_map, boxQ_coeff_zero, map_one]) ?_ ?_ j
  · intro z hz
    rw [boxQ_eval]
    exact (inner_disk cubic hz hY cubic_degree hgraph A).1
  · intro z hz
    rw [rootQ_eq_sub, Polynomial.map_sub, eval_sub, boxQ_eval, boxQ_eval]
    obtain ⟨hu, hb⟩ := inner_disk cubic hz hY cubic_degree hgraph A
    exact occupied_bound hu (inner_disk cubic hz hY cubic_degree hgraph (A.erase x)).1 (hb x hx)

end Magnetization.Certificate.Inner
