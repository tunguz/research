import Turns.ReciprocalSharp
import Turns.Pressure

/-!
# The canonical plus-sign spin transport

The signed turn coefficient and scalar turn coefficient both equal `1 / √2`.
At multiplier `1 / 4` the fourth and sixth pressure coefficients agree with
the cubic pressure, while the eighth is `135 / 2 + 48 √2`.
-/

noncomputable section
namespace Turns.Reciprocal.Chart

/-- Both perpendicular weights of the canonical reciprocal spinor transport. -/
def canonicalWeight : ℂ := 1 / (Real.sqrt 2 : ℂ)

private theorem root_sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem canonical_traces :
    (traces 1 canonicalWeight canonicalWeight).h4 = -4 ∧
    (traces 1 canonicalWeight canonicalWeight).h6 = -44 ∧
    (traces 1 canonicalWeight canonicalWeight).h8 = -180 - 128 * (Real.sqrt 2 : ℂ) := by
  have hb : canonicalWeight^2 = 1/2 := by
    rw [canonicalWeight, div_pow, root_sq, one_pow]
  have he : (Real.sqrt 2 : ℂ) = 2 * canonicalWeight := by
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro he
      have hs := root_sq
      rw [he] at hs
      norm_num at hs
    rw [canonicalWeight, ← mul_div_assoc, eq_div_iff hn, ← sq, root_sq, mul_one]
  have h3 : canonicalWeight^3 = canonicalWeight / 2 := by rw [pow_succ, hb]; ring
  have h4 : canonicalWeight^4 = 1/4 := by rw [pow_mul canonicalWeight 2 2, hb]; ring
  have h5 : canonicalWeight^5 = canonicalWeight / 4 := by rw [pow_succ, h4]; ring
  have h6 : canonicalWeight^6 = 1/8 := by rw [pow_mul canonicalWeight 2 3, hb]; ring
  have h7 : canonicalWeight^7 = canonicalWeight / 8 := by rw [pow_succ, h6]; ring
  have h8 : canonicalWeight^8 = 1/16 := by rw [pow_mul canonicalWeight 2 4, hb]; ring
  rw [he]
  simp only [traces, hb, h3, h4, h5, h6, h7, h8]
  refine ⟨?_,?_,?_⟩
  · ring
  · linear_combination -56 * hb
  · linear_combination -224 * hb

theorem canonical_eighth_ne :
    (135 : ℂ)/2 + 48 * (Real.sqrt 2 : ℂ) ≠ 375/2 := by
  intro h
  have hr : (Real.sqrt 2 : ℂ) = 5/2 := by linear_combination h / 48
  have hs := root_sq
  rw [hr] at hs
  norm_num at hs

/-- At order `n`, the pressure contribution of half-trace `h` is `-12 λ h / n`. -/
theorem canonical_pressure :
    -(1/4 : ℂ) * (12 * (traces 1 canonicalWeight canonicalWeight).h4) / 4 =
      ↑(Pressure.coeff 4) ∧
    -(1/4 : ℂ) * (12 * (traces 1 canonicalWeight canonicalWeight).h6) / 6 =
      ↑(Pressure.coeff 6) ∧
    -(1/4 : ℂ) * (12 * (traces 1 canonicalWeight canonicalWeight).h8) / 8 =
      135/2 + 48 * (Real.sqrt 2 : ℂ) ∧
    -(1/4 : ℂ) * (12 * (traces 1 canonicalWeight canonicalWeight).h8) / 8 ≠
      ↑(Pressure.coeff 8) := by
  obtain ⟨h4,h6,h8⟩ := canonical_traces
  rw [h4, h6, h8, Pressure.coeff_four, Pressure.coeff_six, Pressure.coeff_eight]
  push_cast
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  apply canonical_eighth_ne
  linear_combination h

end Turns.Reciprocal.Chart
