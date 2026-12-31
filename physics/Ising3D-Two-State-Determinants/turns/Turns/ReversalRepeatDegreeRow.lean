import Turns.ReversalRepeatDegreeLine
import Turns.ReversalPolesWalk

/-! # Extracting the determinant defect from the integral walk rows -/
noncomputable section
namespace Turns.Reversal.Poles.RepeatWalk
open Repeated RepeatDegree PowerSeries

private theorem input_line {R : Type*} [CommRing R] (h J : R) :
    input h J 0 = line h J := by
  funext j
  fin_cases j <;> simp [input, line]; ring

variable (K : Type*) [Field K] [CharZero K]

theorem row_on_line (n : ℕ) (hn : n ≠ 0) :
    ((W K n).map MvPolynomial.constantCoeff : K⟦X⟧) =
    MvPolynomial.eval₂Hom (Int.castRingHom _)
      (line (algebraMap ℚ K⟦X⟧ (1/2)) X) (T (2*n)) := by
  rw [W_constant n hn, ← Polynomial.coeToPowerSeries.ringHom_apply,
    MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr (RingHom.ext_int _ _) _ rfl
  change Polynomial.coeToPowerSeries.ringHom ∘
    input (Polynomial.C ((2:K)⁻¹)) Polynomial.X 0 = _
  rw [map_input]
  have hz : Polynomial.coeToPowerSeries.ringHom ∘ (0 : Fin 6 → Polynomial K) = 0 := by
    funext j; exact map_zero _
  rw [hz, input_line, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X,
    PowerSeries.algebraMap_apply]
  norm_num

theorem defect_row (n : ℕ) (hn : n ≠ 0) :
    MvPolynomial.constantCoeff ((W K n).coeff 1) =
    coeff 1 (MvPolynomial.eval₂Hom (Int.castRingHom _)
      (line (algebraMap ℚ K⟦X⟧ (1/2)) X) (T (2*n))) := by
  rw [← row_on_line K n hn, Polynomial.coeff_coe, Polynomial.coeff_map]

end Turns.Reversal.Poles.RepeatWalk
