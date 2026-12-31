import Turns.ReversalMomentResidueSubstMap

/-!
# Coefficient bridge for the last pole

The two sides are the original marker determinant and the logarithm of
the normalized weighted symbol. The coefficient ring may have arbitrary
ramification. The argument compares finite bidegrees without evaluating
the parameter series at a point.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries LastPole.Tensor ReversalTensor RepeatDegree
open Reversal.Poles (integers Pt)

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {Y : Pt K}

private def liftMarker (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Polynomial (integers K) →+* (Bond K)⟦X⟧ :=
  (PowerSeries.map ReversalTensor.scalar).comp
    (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (integers K).subtype))

private theorem liftC (x : integers K) :
    liftMarker K (Polynomial.C x) = C (ReversalTensor.scalar (x:K)) := by
  simp [liftMarker]

private theorem liftLine (x : integers K) :
    liftMarker K (Polynomial.X * Polynomial.C x) = line (x:K) := by
  rw [map_mul,liftC,line]
  congr 1
  simp [liftMarker]

open scoped Polynomial

theorem transpose_symbol (M : Marker Y) (h x j q p e g b : integers K) (hh : 2*h=1)
    (hy : M.y = point ((1-Polynomial.X*Polynomial.C x)*Polynomial.C h)
        (Polynomial.X*Polynomial.C j) (Polynomial.X*Polynomial.C q)
        (Polynomial.X*Polynomial.C p) (Polynomial.X*Polynomial.C e)
        (Polynomial.X*Polynomial.C g) (Polynomial.X*Polynomial.C b)) :
    transpose _ M.axisSeries = C (denominator K) *
      ι K (symbol (x:K) (j:K) (q:K) (p:K) (e:K) (g:K) (b:K)) := by
  have hh' := congrArg (integers K).subtype hh
  rw [map_mul, map_one, map_ofNat] at hh'
  have hpoint : (fun i => PowerSeries.map ReversalTensor.scalar (M.mark i)) =
      liftMarker K ∘ M.y := rfl
  rw [M.transpose_axis,hpoint,hy,map_point,bonds_clear (h:=(h:K)) _ _ _ _ _ _ _ hh']
  rw [map_mul,map_sub,map_one,liftLine,liftC,liftLine,liftLine,liftLine,liftLine,liftLine,liftLine]

variable [CharZero K]

theorem log_match (M : Marker Y) (h x j q p e g b : integers K) (hh : 2*h=1)
    (hy : M.y = point ((1-Polynomial.X*Polynomial.C x)*Polynomial.C h)
        (Polynomial.X*Polynomial.C j) (Polynomial.X*Polynomial.C q)
        (Polynomial.X*Polynomial.C p) (Polynomial.X*Polynomial.C e)
        (Polynomial.X*Polynomial.C g) (Polynomial.X*Polynomial.C b)) (m n : ℕ) :
    (coeff m (coeff n (logOf M.axisSeries))).coeff 0 =
      (coeff n (bonds K (coeff m
        (logOf (symbol (x:K) (j:K) (q:K) (p:K) (e:K) (g:K) (b:K)))))).coeff 0 := by
  have he := transpose_symbol M h x j q p e g b hh hy
  have hc : constantCoeff (ι K (symbol (x:K) (j:K) (q:K) (p:K) (e:K) (g:K) (b:K))) = 1 := by
    rw [ι, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      symbol_const,map_one]
  rw [project_log M.constant_axis hc he, ι, log_map _ _ (symbol_const _ _ _ _ _ _ _), coeff_map]

end Turns.ReversalMoment.Cone
