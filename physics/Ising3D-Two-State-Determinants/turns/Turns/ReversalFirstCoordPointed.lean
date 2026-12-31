import Turns.ReversalFirstCoordSeries
import Turns.CycleTransformPointed

/-!
# Pointed moments at the uniform first pole

A finite formula valid modulo any ideal where the transformed resolvent
matrix becomes nilpotent. There is no division by a trace length.
-/

noncomputable section
namespace Turns.ReversalFirst
open CyclicAlgebra PowerSeries CycleSeries

variable {R : Type*} [CommRing R]

theorem moment_pointed (δ h : R) (A B C : Walk.Mat R) (hK : A - C = !![1,0;0,δ])
    (X : Full R) (N : ℕ)
    (hu : IsUnit (1 - U₀ h * couple C B).det)
    (ht : transform (U₀ h) (couple C B) = X)
    (hn : (Matrix.diagonal (g δ h) * (lift R).mapMatrix X)^N = 0) (n : ℕ) :
    Walk.moment (Walk.rule A C (fun _ _ => B)) (n+1) =
      ∑ j ∈ Finset.range N, (PowerSeries.coeff n (pointed δ h X j)).coeff 0 := by
  have he := ReversalFirst.det_series δ h A B C hK X hu ht
  have hc : constantCoeff (remaining δ h (couple C B) X) = 1 := by
    have hcc := congrArg constantCoeff he
    rwa [LogDet.constantCoeff_detSeries, map_mul, Precision.straight_cc, one_mul, eq_comm] at hcc
  have h := congrArg (fun p : Walk.Laurent R => p.coeff 0)
    (LogDet.coeff_logDerivative (Walk.symbol (Walk.rule A C (fun _ _ => B))) n)
  rw [he, Precision.straight_mul _ _ _ hc, derivative_remaining _ _ _ _ N hn, mul_assoc,
    mul_invOfUnit _ 1 hc, mul_one, map_neg, map_sum,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_inj] at h
  exact h.symm

end Turns.ReversalFirst
