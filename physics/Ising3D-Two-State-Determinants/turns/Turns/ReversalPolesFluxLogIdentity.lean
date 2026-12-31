import Turns.AxisLog

/-!
# The truncated formal logarithm of a product

The grading variable marks powers of the two inputs. Each fixed coefficient
through order N only needs the first N summands of the logarithm. Thus the
identities below do not require convergence of the series at any point.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries Finset

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem coeff_log_truncation (f : R⟦X⟧) (hf : constantCoeff f = 0)
    (N n : ℕ) (hn : n ≤ N) :
    coeff n (logOf (1-f)) =
      ∑ j ∈ range N, algebraMap ℚ R (-1 / ((j : ℚ)+1)) * coeff n (f^(j+1)) := by
  rw [Axis.coeff_log_complement f hf n, sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, div_zero, map_zero, zero_mul, add_zero]
  apply sum_subset (range_mono hn)
  intro j _ hj
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr hf
  rw [hg, mul_pow, coeff_X_pow_mul', ite_eq_right (by simp only [mem_range] at hj; omega), mul_zero]

theorem coeff_log_product (f g : R⟦X⟧) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (N n : ℕ) (hn : n ≤ N) :
    (∑ j ∈ range N, algebraMap ℚ R (-1 / ((j : ℚ)+1)) * coeff n ((f+g-f*g)^(j+1))) =
      ∑ j ∈ range N, algebraMap ℚ R (-1 / ((j : ℚ)+1)) * coeff n (f^(j+1) + g^(j+1)) := by
  have hc : constantCoeff (f+g-f*g) = 0 := by simp [hf, hg]
  simp only [map_add, mul_add, sum_add_distrib]
  rw [← coeff_log_truncation _ hc N n hn, ← coeff_log_truncation _ hf N n hn,
    ← coeff_log_truncation _ hg N n hn, show 1-(f+g-f*g) = (1-f)*(1-g) by ring,
    Axis.logOf_mul _ _ (by simp [hf]) (by simp [hg]), map_add]

theorem coeff_log_identity (x y : R) (N n : ℕ) (hn : n < N) :
    (∑ j ∈ range N, algebraMap ℚ R (-1 / ((j : ℚ)+1)) *
      coeff n ((X * C x + X * C y - X^2 * C x * C y)^(j+1))) =
      ∑ j ∈ range N, algebraMap ℚ R (-1 / ((j : ℚ)+1)) *
        coeff n ((X * C x)^(j+1) + (X * C y)^(j+1)) := by
  rw [show X^2 * C x * C y = X * C x * (X * C y) by ring]
  exact coeff_log_product _ _ (by simp) (by simp) N n hn.le

theorem series_log_identity (x y : R) (N n : ℕ) (hn : n < N) :
    coeff n (∑ j ∈ range N, C (algebraMap ℚ R (-1 / ((j : ℚ)+1))) *
      (X * C x + X * C y - X^2 * C x * C y)^(j+1)) =
    coeff n (∑ j ∈ range N, C (algebraMap ℚ R (-1 / ((j : ℚ)+1))) *
      ((X * C x)^(j+1) + (X * C y)^(j+1))) := by
  simp only [map_sum, coeff_C_mul]
  exact coeff_log_identity x y N n hn

end Turns.Reversal.Straight.Flux
