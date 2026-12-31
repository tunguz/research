import Turns.ReversalProjectionScalar
import Turns.ReversalProjectionMomentsChange

/-! # Transport of the scalar law along injections of rational algebras -/
noncomputable section
namespace Turns.ReversalMixed.Raw
open PowerSeries Reversal.ProjectionMoments.Pole

variable {S L : Type*} [CommRing S] [Algebra ℚ S] [Field L] [CharZero L]

theorem scalar_lift (law : ScalarLaw L) (φ : S →+* L) (hinj : Function.Injective φ)
    (v M B ρ ℓ P E Q χ : S) (hv : 2*v = 1) (hρ : ρ ≠ 0)
    (n N : ℕ) (hn : 0 < n) :
    (n:S) * coeff n (Explicit.full M B ρ ℓ (χ*P) (χ*E) (χ*Q) N) =
    -6 * coeff N (geom χ ρ ℓ (column v M B P E Q n)) := by
  apply hinj
  have hc : φ v = (2:L)⁻¹ := by
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    simpa only [map_mul,map_ofNat,map_one] using congrArg φ hv
  simp only [map_mul,map_neg,map_ofNat,map_natCast]
  rw [← coeff_map,← coeff_map,Projection.Jet.full_map,geom_map,col_map,← geom_scale,geom_one,hc]
  simp only [map_mul]
  exact law _ _ _ _ _ _ _ ((map_ne_zero_iff φ hinj).mpr hρ) n N hn

end Turns.ReversalMixed.Raw
