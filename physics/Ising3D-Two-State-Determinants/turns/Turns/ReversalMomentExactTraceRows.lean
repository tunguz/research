import Turns.ReversalMomentExactTraceAlgebra

/-!
# The logarithm of the marked determinant gives the actual trace rows

The factor of three comes from dividing the six rooted copies by the
change from bond degree 2n to pair degree n. The polynomial coefficients
on the right are integral before the parameter marker is evaluated.
-/

noncomputable section
namespace Turns.ReversalMoment.Marker
open PowerSeries Walk ReversalTensor
open Reversal.Poles (integers reduced)
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {Y : Reversal.Poles.Pt K}

theorem mark_poly (M : Marker Y) (m n : ℕ) :
    coeff m (MvPolynomial.eval₂Hom (Int.castRingHom K⟦X⟧) M.mark (reduced (2*n))) =
      (((M.poly n).coeff m) : K) := by
  let φ : Polynomial (integers K) →+* K⟦X⟧ :=
    Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (integers K).subtype)
  have e : φ (M.poly n) =
      MvPolynomial.eval₂Hom (Int.castRingHom K⟦X⟧) M.mark (reduced (2*n)) := by
    rw [poly, MvPolynomial.map_eval₂Hom, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    rfl
  rw [← e]
  change coeff m (((M.poly n).map (integers K).subtype : Polynomial K) : K⟦X⟧) = _
  rw [Polynomial.coeff_coe, Polynomial.coeff_map]
  rfl

variable [CharZero K]

theorem axis_log (M : Marker Y) (m n : ℕ) (hn : 0 < n) :
    (coeff m (coeff (2*n) (logOf M.axisSeries))).coeff 0 * (n : K) =
      -3 * (((M.poly n).coeff m) : K) := by
  have : CharZero K⟦X⟧ := charZero_of_injective_algebraMap (algebraMap K K⟦X⟧).injective
  have h := congrArg (coeff m) (log_restore M.mark n hn)
  rw [coeff_mul_natCast, neg_mul, map_neg, coeff_ofNat_mul, M.mark_poly] at h
  rw [axisSeries, RepeatDegree.log_map _ _ (constant_series _),
    coeff_map, coeff_phaseMap, neg_mul]
  exact h

/-- A Laurent representation in the local variable, coefficient by coefficient,
suffices to produce the all-order data. No convergence of a formal logarithm at
the pole is required. -/
def dataOfLog (M : Marker Y) (f : ℕ → K[T;T⁻¹])
    (hf : ∀ m n : ℕ, 0 < n → coeff n (Decay.expand (f m)) =
      -(M.t^m / 3) * (coeff m (coeff (2*n) (logOf M.axisSeries))).coeff 0) :
    LogData Y ℕ :=
  M.data f (by
    intro m n hn
    rw [traceCoeff, hf _ _ hn, mul_assoc, M.axis_log _ _ hn]
    ring)

end Turns.ReversalMoment.Marker
