import Turns.CircuitBinomial
import Mathlib.NumberTheory.Padics.MahlerBasis

/-!
# Integrality of binomial coefficients away from a denominator prime

The binomial operation on the p-adic integers comes from the Mahler basis.
Its image in the p-adic field agrees with the rational falling product.
-/

namespace Turns.Circuit

/-- A p-integral rational exponent gives a p-integral binomial series. -/
theorem binom_integral {p : ℕ} [Fact p.Prime] {r : ℚ}
    (hr : 0 ≤ padicValRat p r) (k : ℕ) : 0 ≤ padicValRat p (binom r k) := by
  rw [← Padic.valuation_ratCast (p := p)] at hr
  let x : ℤ_[p] := (r : ℚ_[p]).lift ((Padic.norm_le_one_iff_val_nonneg _).mpr hr)
  have h : (binom r k : ℚ_[p]) = ((Ring.choose x k : ℤ_[p]) : ℚ_[p]) := by
    rw [binom_eq_choose]
    change Rat.castHom ℚ_[p] (Ring.choose r k) = PadicInt.Coe.ringHom (Ring.choose x k)
    rw [Ring.map_choose, Ring.map_choose]
    rfl
  rw [← Padic.valuation_ratCast (p := p), h]
  exact PadicInt.valuation_coe_nonneg

end Turns.Circuit
