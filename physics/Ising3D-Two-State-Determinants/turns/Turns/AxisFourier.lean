import Turns.Axis
import Turns.AxisStraight

/-!
# Fourier specialization of the signed ray determinant

Place all six rays in the same formal power series ring over the three Laurent
variables. Their geometric series solve the denominator equations needed in
the signed determinant identities, with no analytic convergence assumptions.
-/

noncomputable section

namespace Turns.Axis

open PowerSeries
open LaurentPolynomial (T)

variable {K : Type*} [Field K]

private def axisInjection (i : Fin 3) : LaurentPolynomial K →+* AxisRing K :=
  let e := (LaurentPolynomial.C (R := LaurentPolynomial K)).comp LaurentPolynomial.C
  ![AddMonoidAlgebra.mapRingHom ℤ e,
    LaurentPolynomial.C.comp (AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.C),
    LaurentPolynomial.C.comp LaurentPolynomial.C] i

private theorem axisInjection_C (i : Fin 3) (c : K) :
    axisInjection i (LaurentPolynomial.C c) = embed c := by
  fin_cases i <;>
    simp [-LaurentPolynomial.single_eq_C_mul_T, axisInjection, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.mapRingHom_single] <;> rfl

private theorem axisInjection_T (i : Fin 3) (m : ℤ) :
    axisInjection i (T m) = (axisPhase i m : AxisRing K) := by
  fin_cases i <;> simp [-LaurentPolynomial.single_eq_C_mul_T, axisInjection, axisPhase, T, AddMonoidAlgebra.mapRingHom_single]

/-- The one-step weight `X zᵢᵐ`, with m = 1 or -1 for oriented rays. -/
def stepWeight (m : ℤ) (i : Fin 3) : PowerSeries (AxisRing K) :=
  C (axisPhase i m) * X

private def rayWeight (a : K) (m : ℤ) (i : Fin 3) : PowerSeries (AxisRing K) :=
  PowerSeries.map (axisInjection i) (ray m (run a))

private theorem rayWeight_eq (a : K) (m : ℤ) :
    (1 - C (embed a) • stepWeight m) * rayWeight a m = stepWeight m := by
  funext i
  have h := congrArg (PowerSeries.map (axisInjection i)) (ray_run_mul_denominator a m)
  simp only [map_mul, map_sub, map_one, map_C, axisInjection_C, axisInjection_T, map_X,
    mul_assoc] at h
  exact (mul_comm (G := PowerSeries (AxisRing K)) _ _).trans h

private theorem straightDet_eq (a : K) :
    straightDet (C (embed a)) (stepWeight 1) (stepWeight (-1)) = straightDetSeries a := by
  rw [straightDet, straightDetSeries, Fintype.prod_prod_type, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine (mul_pow (M := PowerSeries (AxisRing K)) _ _ 2).trans ?_
  simp [stepWeight, mul_assoc]

private theorem map_signedRuns_eq (a t : K) (i : Fin 3) :
    rayWeight a 1 i + C (embed t) * rayWeight a (-1) i =
      PowerSeries.map (axisInjection i) (signedRuns a t) := by
  rw [signedRuns, map_mul, ray_C, map_add, map_mul, map_C, axisInjection_C]
  rfl

variable [CharZero K]

/-- Multipliers on the negative rays in the two canonical sign patterns. -/
def raySigns (b : Pattern) (s : ℚ) : Fin 3 → PowerSeries (AxisRing K) :=
  let sign (t : ℚ) := C (embed (algebraMap ℚ K t))
  let t := if b = .uniform then s else -s
  ![sign s, sign t, sign t]

private theorem combinedRuns_eq (a : K) (b : Pattern) (s : ℚ) :
    rayWeight a 1 + raySigns b s * rayWeight a (-1) =
      ![R1 a b s, R2 a b s, R3 a b s] := by
  let t := if b = .uniform then s else -s
  funext i
  fin_cases i
  · exact map_signedRuns_eq a (algebraMap ℚ K s) 0
  · refine (map_signedRuns_eq a (algebraMap ℚ K t) 1).trans ?_
    simp [axisInjection, PowerSeries.map_comp, R2, t]
  · refine (map_signedRuns_eq a (algebraMap ℚ K t) 2).trans ?_
    simp [axisInjection, PowerSeries.map_comp, R3, t]

/-- Include base-field entries as constant power series. -/
def liftScalar : K →+* PowerSeries (AxisRing K) := C.comp embed

omit [CharZero K] in
private theorem matrix_trace_lift (A : Pair K) :
    (liftScalar.mapMatrix A).trace = liftScalar A.trace := by
  simp [Matrix.trace_fin_two]

/-- The twelve-by-twelve Fourier matrix for cyclic turns A, B, D on pairs
12, 23, 31 and their adjugates in the opposite directions. -/
def fourierAdjugate (a : K) (A B D : Pair K) (b : Pattern) (s : ℚ) :=
  signedRays (C (embed a)) (stepWeight 1) (stepWeight (-1)) (raySigns b s)
    (liftScalar.mapMatrix A) (liftScalar.mapMatrix B) (liftScalar.mapMatrix D)
    (liftScalar.mapMatrix A.adjugate) (liftScalar.mapMatrix B.adjugate)
    (liftScalar.mapMatrix D.adjugate)

theorem det_fourierAdjugate (a : K) (A B D : Pair K) (b : Pattern) (s : ℚ) :
    (fourierAdjugate a A B D b s).det = straightDetSeries a *
      factor (R1 a b s) (R2 a b s) (R3 a b s) (C (embed A.det)) (C (embed B.det))
        (C (embed D.det)) (C (embed (A * B * D).trace)) ^ 2 := by
  have hadj := RingHom.map_adjugate (R := K) (S := PowerSeries (AxisRing K))
    (n := Fin 2) liftScalar
  have hdet := RingHom.map_det (R := K) (S := PowerSeries (AxisRing K))
    (n := Fin 2) liftScalar
  rw [fourierAdjugate, hadj A, hadj B, hadj D,
    det_signed_adjugate _ _ _ _ _ _ _ _ _ (rayWeight_eq a 1) (rayWeight_eq a (-1)),
    straightDet_eq, combinedRuns_eq, ← hdet A, ← hdet B, ← hdet D,
    ← map_mul liftScalar.mapMatrix A B,
    ← map_mul liftScalar.mapMatrix (A * B) D, matrix_trace_lift]
  rfl

/-- Six independent ordered scalar turn weights, in order 12, 23, 31, 21, 32, 13. -/
def fourierScalar (a u v w x y z : K) (b : Pattern) (s : ℚ) :=
  signedRays (C (embed a)) (stepWeight 1) (stepWeight (-1)) (raySigns b s)
    (liftScalar u • 1) (liftScalar v • 1) (liftScalar w • 1)
    (liftScalar x • 1) (liftScalar y • 1) (liftScalar z • 1)

theorem det_fourierScalar (a u v w x y z : K) (b : Pattern) (s : ℚ) :
    (fourierScalar a u v w x y z b s).det = straightDetSeries a *
      factor (R1 a b s) (R2 a b s) (R3 a b s) (C (embed (u*x))) (C (embed (v*y)))
        (C (embed (w*z))) (C (embed (u*v*w + z*y*x))) ^ 2 := by
  rw [fourierScalar,
    det_signed_scalar _ _ _ _ _ _ _ _ _ _ _ _ (rayWeight_eq a 1) (rayWeight_eq a (-1)),
    straightDet_eq, combinedRuns_eq]
  simp only [liftScalar, RingHom.comp_apply, map_add, map_mul]
  rfl

end Turns.Axis
