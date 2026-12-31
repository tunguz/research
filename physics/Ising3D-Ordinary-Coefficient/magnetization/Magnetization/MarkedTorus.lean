import Magnetization.MarkedGraph
import Magnetization.CertificateQpoly

/-!
# The marked quotient on the periodic cube

Translations carry a marked site to any other site. This identifies the
numerator of the one-site quotient with the logarithmic derivative
numerator divided by the volume, before stabilization of the Newton sums.
-/

open IsingGalois Polynomial
open scoped PowerSeries

noncomputable section
namespace Magnetization

/-- Every translation is a graph automorphism of the periodic cube. -/
def torusTranslation {L : ℕ} (v : Torus L) : torusGraph L ≃g torusGraph L where
  toEquiv := Equiv.addLeft v
  map_rel_iff' := by
    intro x y
    simp [torusGraph, SimpleGraph.fromRel_adj, add_assoc]

/-- The volume factor is the number of equivalent choices of marked site. -/
theorem derivative_QV_marked (L : ℕ) [NeZero L] (o : Torus L) :
    X * derivative (QV L) = ((L ^ 3 : ℕ) : (ℤ[X])[X]) * markedQ (torusGraph L) o := by
  have hcard : Fintype.card (Torus L) = L ^ 3 := by
    simp [Torus, ZMod.card]
  rw [QV, ← hcard]
  apply derivative_eq_marked
  intro x
  exact ⟨torusTranslation (x - o), sub_add_cancel x o⟩

/-- The series expansion in the activity variable of the one-site ratio
`Qᵒ / Q`, with polynomial coefficients in the temperature variable. -/
def markedSeries (L : ℕ) [NeZero L] (o : Torus L) : (ℤ[X])⟦X⟧ :=
  ((markedQ (torusGraph L) o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) *
    PowerSeries.invOfUnit (QV L : (ℤ[X])⟦X⟧) 1

/-- The denominator has constant term one, so this is formal division
over the integers, with no extension of the coefficient ring. -/
theorem markedSeries_mul_QV (L : ℕ) [NeZero L] (o : Torus L) :
    markedSeries L o * (QV L : (ℤ[X])⟦X⟧) =
      (markedQ (torusGraph L) o : (ℤ[X])⟦X⟧) := by
  rw [markedSeries, mul_assoc, PowerSeries.invOfUnit_mul _ _
    (Certificate.Outer.Qpoly_coeff_zero (torusGraph L)), mul_one]

theorem marked_zero (L : ℕ) [NeZero L] (o : Torus L) :
    PowerSeries.coeff 0 (markedSeries L o) = 0 := by
  rw [markedSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    Polynomial.constantCoeff_coe, markedQ_coeff_zero, zero_mul]

/-- The sign convention for the Newton sums is the one used in LLQS. -/
theorem marked_newton (L : ℕ) [NeZero L] (o : Torus L) (j : ℕ) :
    -(PowerSeries.coeff j (markedSeries L o)).map (Int.castRingHom ℚ) = newtonSum L j := by
  have hL : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne L))
  rw [newtonSum, logDerivCoeff, derivative_QV_marked L o, ← C_eq_natCast, coe_mul,
    coe_C, mul_assoc, PowerSeries.coeff_C_mul, Polynomial.map_mul, Polynomial.map_natCast,
    ← C_eq_natCast, ← smul_eq_C_mul, Nat.cast_pow, smul_smul, inv_mul_cancel₀ hL, one_smul]
  rfl

end Magnetization
