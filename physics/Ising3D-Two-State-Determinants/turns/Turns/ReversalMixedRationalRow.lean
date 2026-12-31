import Turns.ReversalMixedMatch

/-!
# Integral realization of the second mixed row

Before reading the moving principal part, transfer the characteristic-zero
fraction to the valuation ring. Its denominator has constant coefficient one.
-/
noncomputable section
namespace Turns.ReversalMixed.Match
open scoped PowerSeries Polynomial
open Polynomial hiding factor
open Projection Projection.Mixed Decay.PoleGroup Reversal.Poles

private theorem lift_fraction {R K : Type*} [CommRing R] [Field K] [CharZero K]
    (φ : R →+* K) (hinj : Function.Injective φ)
    (M B P E Q : R) (m : ℕ) (i : Degree) (a p : R[X])
    (ha : IsUnit (↑a : R⟦X⟧))
    (h : row (φ M) (φ B) (φ P) (φ E) (φ Q) m i * ↑(a.map φ) =
      (↑(p.map φ) : K⟦X⟧)) :
    ∃ g : R⟦X⟧, g * ↑a = (↑p : R⟦X⟧) ∧
      liftRow φ M B P E Q m i = PowerSeries.X * d⁄dX g := by
  obtain ⟨v,hv⟩ := ha.exists_right_inv
  let g : R⟦X⟧ := ↑p*v
  have hg : g * ↑a = (↑p : R⟦X⟧) := by rw [show g = ↑p*v from rfl,mul_assoc,mul_comm v,hv,mul_one]
  refine ⟨g,hg,?_⟩
  have hm : row (φ M) (φ B) (φ P) (φ E) (φ Q) m i = PowerSeries.map φ g := by
    apply (ha.map (PowerSeries.map φ)).mul_right_cancel
    rw [← map_mul,hg,← polynomial_map_coe,← polynomial_map_coe,h]
  apply PowerSeries.map_injective φ hinj
  rw [liftRow_map,thermal,eRow,map_mul,PowerSeries.map_X,hm]
  congr 1
  ext1 n
  simp only [PowerSeries.coeff_derivative,PowerSeries.coeff_map,map_mul,map_add,map_natCast,map_one]

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem liftRow_second (B P Q : integers K) :
    ∃ g : (integers K)⟦X⟧,
      g * ↑((factor (1-B)*factor (1+B))^2 : (integers K)[X]) =
        (↑(-X^2 * (C (B*P)*X - factor 1*C Q - X*factor (1-B))^2 : (integers K)[X]) :
          (integers K)⟦X⟧) ∧
      liftRow (integers K).subtype 1 B P 1 Q 2 (2,0,0) = PowerSeries.X * d⁄dX g := by
  apply lift_fraction _ (integers K).subtype_injective
  · rw [PowerSeries.isUnit_iff_constantCoeff,constantCoeff_coe]
    simp [factor,coeff_zero_eq_eval_zero]
  · simpa [numerator,factor] using square (1:K) B P 1 Q

end Turns.ReversalMixed.Match
