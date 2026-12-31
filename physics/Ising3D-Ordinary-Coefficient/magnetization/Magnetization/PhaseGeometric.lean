import Magnetization.Phase

/-! # Pointwise Fourier expansion of the Poisson kernel -/

noncomputable section
namespace Magnetization

/-- The positive frequencies of the Poisson kernel come directly from the
geometric series at radius `(1-u)/(1+u)`. -/
theorem phase_geometric {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (z w : Circle) :
    poisson u z w = 1 + 2 * ∑' m : ℕ,
      ((↑(z / w) : ℂ) ^ (m + 1)).re * ((1 - u) / (1 + u)) ^ (m + 1) := by
  let r := (1 - u) / (1 + u)
  let a := (↑(z / w) : ℂ)
  let q := a * (r : ℂ)
  have hr0 : 0 < r := div_pos (sub_pos.mpr hu1) (by positivity)
  have hr1 : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hq : ‖q‖ = r := by
    rw [show q = a * (r : ℂ) by rfl, norm_mul, Circle.norm_coe,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, one_mul]
  have hsum : HasSum (fun m : ℕ ↦ q ^ (m + 1)) ((1 - q)⁻¹ - 1) := by
    have hs := hasSum_geometric_of_norm_lt_one (hq.trans_lt hr1)
    simpa only [Finset.sum_range_one, pow_zero] using (hasSum_nat_add_iff' 1).2 hs
  have hreal : (∑' m : ℕ, (a ^ (m + 1)).re * r ^ (m + 1)) = ((1 - q)⁻¹ - 1).re := by
    apply HasSum.tsum_eq
    convert Complex.hasSum_re hsum using 1
    funext m
    rw [show q = a * (r : ℂ) by rfl, mul_pow, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have hqre : q.re = a.re * r := Complex.re_mul_ofReal a r
  have he : Complex.normSq (1 - q) = 1 + r ^ 2 - 2 * (a.re * r) := by
    rw [Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq q,
      hq, one_mul, Complex.conj_re, hqre]
  have hd : 0 < 1 + r ^ 2 - 2 * (a.re * r) := by
    rw [← he, Complex.normSq_pos]
    intro h
    have h' := sub_eq_zero.mp h
    rw [← h', norm_one] at hq
    exact (ne_of_lt hr1) hq.symm
  have he' : 1 - (1 + a.re) / 2 * (1 - u ^ 2) =
      (1 + r ^ 2 - 2 * (a.re * r)) * (1 + u) ^ 2 / 4 := by
    dsimp only [r]
    field_simp
    ring
  change u / (1 - (1 + a.re) / 2 * (1 - u ^ 2)) =
    1 + 2 * ∑' m : ℕ, (a ^ (m + 1)).re * r ^ (m + 1)
  rw [hreal, Complex.sub_re, Complex.one_re, Complex.inv_re, he, Complex.sub_re,
    Complex.one_re, hqre, he']
  generalize hD : 1 + r ^ 2 - 2 * (a.re * r) = D at hd ⊢
  field_simp
  rw [← hD]
  dsimp only [r]
  field_simp
  ring

end Magnetization
