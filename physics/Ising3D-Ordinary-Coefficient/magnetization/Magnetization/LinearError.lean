import Magnetization.Extraction

/-!
# Centering and rounding at the saddle

The Taylor remainder is the only input which requires a contour estimate.
Its coefficient is only needed when the column index is positive. The other
two terms cost at most one derivative bound divided by the order, each.
-/

open Polynomial

noncomputable section

namespace Magnetization

/-- Remove the value and linear term of a polynomial at the real saddle. -/
def linearRemainder (T : ℝ[X]) (r : ℝ) : ℝ[X] :=
  T - C (T.eval r) - T.derivative.eval r • (X - C r)

/-- The correction for a unit slope is between zero and `1/n`. -/
theorem abs_extract_centered_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    |extract n k (X - C ((k : ℝ) / (n + k)))| ≤ 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (n : ℝ) ≤ n + k - 1 := by linarith
  have hd' := hn'.trans_le hd
  rw [extract_centered hn hk, abs_of_nonneg (by positivity)]
  exact div_le_div₀ zero_le_one ((div_le_one (by positivity : (0 : ℝ) < n + k)).2 (by linarith))
    hn' hd

/-- Add the Taylor correction and the rounding error. -/
theorem linear_error {n k : ℕ} {T : ℝ[X]} {y r A B : ℝ}
    (hn : 0 < n) (hr : r = (k : ℝ) / (n + k))
    (hry : 0 ≤ y - r) (hyr : y - r ≤ 1 / (n : ℝ))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : |T.derivative.eval r| ≤ A)
    (hdiff : |T.eval y - T.eval r| ≤ A * |y - r|)
    (hrem : 0 < k → |extract n k (linearRemainder T r)| ≤ B) :
    |extract n k T - T.eval y| ≤ 2 * A / n + B := by
  have hround : |T.eval r - T.eval y| ≤ A / n := by
    rw [abs_sub_comm]
    rw [abs_of_nonneg hry] at hdiff
    exact hdiff.trans ((mul_le_mul_of_nonneg_left hyr hA).trans_eq (by ring))
  have hcenter : |extract n k T - T.eval r| ≤ A / n + B := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp only [Nat.cast_zero, zero_div] at hr
      rw [hr, extract_zero, sub_self, abs_zero]
      positivity
    · have hlin : |T.derivative.eval r * extract n k (X - C r)| ≤ A / n := by
        rw [abs_mul]
        have hcor : |extract n k (X - C r)| ≤ 1 / (n : ℝ) := by
          rw [hr]
          exact abs_extract_centered_le hn hk
        exact (mul_le_mul hd hcor (abs_nonneg _) hA).trans_eq (by ring)
      have h := hrem hk
      rw [linearRemainder, map_sub, map_sub, extract_C hn, map_smul, smul_eq_mul] at h
      exact (abs_sub_le_iff.mpr ⟨by linarith [(abs_le.mp h).2, (abs_le.mp hlin).2],
        by linarith [(abs_le.mp h).1, (abs_le.mp hlin).1]⟩)
  exact (abs_sub_le _ (T.eval r) _).trans
    ((add_le_add hcenter hround).trans_eq (by ring))

/-- A uniform derivative bound on the real interval supplies both real errors. -/
theorem linear_error_of_deriv {n k : ℕ} {T : ℝ[X]} {y r A B : ℝ}
    (hn : 0 < n) (hr : r = (k : ℝ) / (n + k))
    (hry : 0 ≤ y - r) (hyr : y - r ≤ 1 / (n : ℝ))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hy : y ≤ 3 / 4)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 4), |T.derivative.eval x| ≤ A)
    (hrem : 0 < k → |extract n k (linearRemainder T r)| ≤ B) :
    |extract n k T - T.eval y| ≤ 2 * A / n + B := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  refine linear_error hn hr hry hyr hA hB (hd r ⟨hr0, by linarith⟩) ?_ hrem
  rcases (sub_nonneg.mp hry).eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun x ↦ T.eval x)
    (fun x ↦ T.derivative.eval x) hlt T.continuous.continuousOn (fun x _ ↦ T.hasDerivAt x)
  have h := hd c ⟨hr0.trans hc.1.le, hc.2.le.trans hy⟩
  rw [heq, abs_div] at h
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hlt.ne'))).mp h

end Magnetization
