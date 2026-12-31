import Turns.CycleTransformDet

/-!
# A finite pointed trace formula at every precision

The nilpotence hypothesis is automatic modulo the N-th power of an
ideal containing the six small coordinates of the transformed block,
by `CycleSeries.nilpotent`. Jacobi's formula lets us point a factor
without division by a trace length or a number of axes.
-/
noncomputable section
namespace Turns.CycleSeries
open CyclicAlgebra PowerSeries

variable {R : Type*} [CommRing R]

/-- Finite resolvent form of Jacobi's identity, including positive characteristic. -/
theorem jacobi_finite {ι T : Type*} [Fintype ι] [DecidableEq ι] [CommRing T]
    (Q E : Matrix ι ι T⟦X⟧) (N : ℕ)
    (he : ∀ i j, d⁄dX (Q i j) = E i j) (hn : Q ^ N = 0) :
    d⁄dX ((1 - Q).det) = -(∑ j ∈ Finset.range N, (E * Q ^ j).trace) * (1 - Q).det := by
  let B := -((∑ j ∈ Finset.range N, Q ^ j) * E)
  have hsum : (1 - Q) * (∑ j ∈ Finset.range N, Q ^ j) = 1 := by
    rw [← neg_sub, neg_mul, mul_geom_sum, hn, zero_sub, neg_neg]
  have hb : (1 - Q) * B = -E := by
    rw [show B = _ from rfl, mul_neg, ← mul_assoc, hsum, one_mul]
  have ht : B.trace = -(∑ j ∈ Finset.range N, (E * Q ^ j).trace) := by
    unfold B
    rw [Matrix.trace_neg, Matrix.trace_mul_comm, Finset.mul_sum, Matrix.trace_sum]
  rw [← ht]
  apply LogDet.deriv_det
  intro i j
  rw [hb, Matrix.sub_apply, map_sub, he, Matrix.neg_apply, Matrix.one_apply]
  split <;> simp

theorem derivative_remaining (δ h : R) (B A : Full R) (N : ℕ)
    (hn : (Matrix.diagonal (g δ h) * (lift R).mapMatrix A)^N = 0) :
    d⁄dX (remaining δ h B A) =
      -(∑ j ∈ Finset.range N, pointed δ h A j) * remaining δ h B A := by
  let Q := Matrix.diagonal (g δ h) * (lift R).mapMatrix A
  let E := Matrix.diagonal (fun i => d⁄dX (g δ h i)) * (lift R).mapMatrix A
  have he (i j : Label) : d⁄dX (Q i j) = E i j := by
    unfold Q E
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, Derivation.leibniz]
    simp [lift_eq, mul_comm]
  rw [remaining, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show d⁄dX (lift R (1 - U₀ h * B).det) = 0 by rw [lift_eq, derivative_C],
    mul_zero, zero_add, jacobi_finite Q E N he hn, mul_comm (lift R _), mul_assoc]
  rfl

theorem moment_pointed (δ h a b u v c d : R) (A : Full R) (N : ℕ)
    (hu : IsUnit (1 - U₀ h * M a b u v c d).det)
    (ht : transform (U₀ h) (M a b u v c d) = A)
    (hn : (Matrix.diagonal (g δ h) * (lift R).mapMatrix A)^N = 0) (n : ℕ) :
    Walk.moment (rule δ a b u v c d) (n+1) =
      ∑ j ∈ Finset.range N, (PowerSeries.coeff n (pointed δ h A j)).coeff 0 := by
  have he := det_series δ h a b u v c d A hu ht
  have hc : constantCoeff (remaining δ h (M a b u v c d) A) = 1 := by
    have hcc := congrArg constantCoeff he
    rwa [LogDet.constantCoeff_detSeries, map_mul, Precision.straight_cc, one_mul, eq_comm] at hcc
  have h := congrArg (fun p : Walk.Laurent R => p.coeff 0)
    (LogDet.coeff_logDerivative (Walk.symbol (rule δ a b u v c d)) n)
  rw [he, Precision.straight_mul _ _ _ hc, derivative_remaining _ _ _ _ N hn, mul_assoc,
    mul_invOfUnit _ 1 hc, mul_one, map_neg, map_sum,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_inj] at h
  exact h.symm

end Turns.CycleSeries
