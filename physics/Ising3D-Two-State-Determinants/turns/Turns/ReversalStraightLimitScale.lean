import Turns.ReversalRepeatStrict
import Turns.ReversalStraightLimit

/-! # Two preliminary reductions at the limiting straight scale -/

namespace Turns.Reversal.Straight
open PowerSeries

/-- The norm of y / χ cannot exceed one. Only the bound on the
normalized logarithmic derivative along a lacunary subsequence is needed. -/
theorem scale_le {F : Type*} [NormedField F] [IsUltrametricDist F]
    (h₃ : ‖(3 : F)‖ < 1) {Q γ : F} (hQ : Q ≠ 0)
    (h : ∀ n : ℕ, 2 ≤ n → ‖Q * (Pressure.z (2*n) : F) * γ ^ n‖ ≤ 1) : ‖γ‖ ≤ 1 := by
  by_contra! hγ
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (1/‖Q‖) hγ
  have hn : 2 ≤ 2 * 3 ^ r := Nat.le_mul_of_pos_right _ (by positivity)
  have he : r ≤ 2 * 3 ^ r := (Nat.lt_pow_self (by decide : 1 < 3)).le.trans
    (Nat.le_mul_of_pos_left _ (by decide))
  have hh := h _ hn
  rw [show 2*(2*3^r) = 4*3^r by ring, norm_mul, norm_mul,
    Repeated.norm_int_unit h₃ (Pressure.z_unit r), mul_one,norm_pow,mul_comm] at hh
  exact (hr.trans_le (pow_le_pow_right₀ hγ.le he)).not_ge
    ((le_div_iff₀ (norm_pos_iff.mpr hQ)).mpr hh)

variable {K : Type*} [Field K] [CharP K 3]

/-- The norm ratio on the R=C=0 stratum. The expression is kept
cross-multiplied to retain validity at vanishing parameters. -/
theorem product_model (D : K) (N : K⟦X⟧)
    (h : let u := C D * X ^ 2
         N * ((1 + u)^2)^6 = (1+u)^3 * (1-u^2)^6 * ((1-u)*(1+u))^12) :
    N = normModel D := by
  let u := C D * X^2
  have hu : IsUnit (1+u) := by
    apply isUnit_iff_constantCoeff.mpr
    simp [u]
  change N * ((1 + u)^2)^6 = (1+u)^3 * (1-u^2)^6 * ((1-u)*(1+u))^12 at h
  have hn : N = (1+u)^9 * (1-u)^18 := by
    apply ((hu.pow 2).pow 6).mul_right_cancel
    rw [h, show 1-u^2 = (1-u)*(1+u) by ring]
    simp only [mul_pow, ← pow_mul]
    ring
  let : CharP K⟦X⟧ 3 := charP_of_injective_ringHom C_injective 3
  have ht : u ^ 9 = C (D ^ 9) * X ^ 18 := by
    rw [show u = C D * X ^ 2 from rfl, mul_pow, ← map_pow, ← pow_mul]
  have hplus : (1+u)^9 = 1 + u^9 := by
    simpa using (add_pow_char_pow (p := 3) (1 : K⟦X⟧) u 2)
  have hminus : (1-u)^9 = 1 - u^9 := by
    simpa using (sub_pow_char_pow (p := 3) (1 : K⟦X⟧) u 2)
  rw [hn, hplus, show (1-u)^18 = ((1-u)^9)^2 by rw [← pow_mul], hminus, ht, normModel]
  ring

end Turns.Reversal.Straight
