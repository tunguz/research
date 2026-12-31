import Turns.ReversalPolesSpatial
import Turns.ReversalPolesSpatialLog

/-! # The logarithm after rescaling by the inverse bond square -/
noncomputable section
namespace Turns.Reversal.Spatial
open PowerSeries RepeatDegree
variable {K : Type*} [Field K] [CharZero K]

private theorem coeff_shift {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (ι : R →+* S) (α : S) (F : R⟦X⟧) (h : F 0 = 1) (m : ℕ) :
    coeff m (logOf (rescale α (PowerSeries.map ι F))) = α^m * ι (coeff m (logOf F)) := by
  let ψ : R⟦X⟧ →+* S⟦X⟧ := (rescale α).comp (PowerSeries.map ι)
  have hh : constantCoeff (ψ X) = 0 := by
    rw [RingHom.comp_apply,map_X,rescale_X,map_mul,constantCoeff_X,mul_zero]
  change coeff m (logOf (ψ F)) = _
  have h0 : constantCoeff F = 1 := h
  rw [← log_comm ψ hh F h0,RingHom.comp_apply,coeff_rescale,coeff_map]


theorem ct_shift_log (F : (Three K)⟦X⟧) (h : constantCoeff F = 1) (m : ℕ) :
    ct K (coeff m (logOf (rescale ((inv3 K)^2) (PowerSeries.map (inc3 K) F)))) =
      (inv K)^(2*m) * inc K (ct3 (coeff m (logOf F))) := by
  have h0 : F 0 = 1 := h
  have hs := coeff_shift (R:=Three K) (S:=L3 K) (inc3 K) (inv3 K^2) F h0 m
  rw [hs, ← pow_mul, ← extRing_inv K, ← map_pow (extRing K),
    ct_scalar, ct_algebraMap]

end Turns.Reversal.Spatial
