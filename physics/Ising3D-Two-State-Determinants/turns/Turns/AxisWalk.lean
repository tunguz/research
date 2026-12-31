import Turns.AxisExclusion
import Turns.WalkSpinCutoff
import Turns.AxisWalkLaurent
import Turns.AxisWalkBlock

/-! # From twelve-state walks to signed axis determinants

The walk matrix records each displacement as an element of the cubic lattice.
The axis calculation records the same exponent in three nested Laurent rings.
Mapping the entries and permuting the states identifies the two determinants.
Logarithms and the projection to displacement zero commute with this change of
coordinates. Thus the finite Fourier exclusions also apply to the walk model
after agreement through order four forces the scalar reversal weight to vanish.
-/

noncomputable section

namespace Turns.Axis

open Walk PowerSeries

private theorem map_logOf {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (P : R⟦X⟧) (h : constantCoeff P = 1) :
    PowerSeries.map f (logOf P) = logOf (PowerSeries.map f P) := by
  have hs : HasSubst (P - 1) := .of_constantCoeff_zero' (by simp [h])
  rw [logOf_eq, logOf_eq, ← map_one (PowerSeries.map f), ← map_sub]
  exact (map_subst (h := f) hs (log R)).trans (by rw [PowerSeries.map_log]; rfl)

/-- The two canonical sign patterns are `(s,s,s)` and `(s,-s,-s)`. -/
def negativeSigns (b : Pattern) (s : ℚ) : Fin 3 → ℂ :=
  let t := if b = .uniform then s else -s
  ![algebraMap ℚ ℂ s, algebraMap ℚ ℂ t, algebraMap ℚ ℂ t]

/-- Turn matrices in order 12, 23, 31, 21, 32, 13. Negative outgoing rays
receive their axis sign. Straight and reversal blocks are set separately by `Walk.rule`. -/
def axisTurns (b : Pattern) (s : ℚ) (A B D E F G : Pair ℂ) : Blocks ℂ :=
  fun u v => (if u.2 then (1 : ℂ) else negativeSigns b s u.1) •
    axes A B D E F G u.1 v.1

private theorem sign_lift (b : Pattern) (s : ℚ) (i : Fin 3) :
    liftScalar (negativeSigns b s i) = raySigns b s i := by
  fin_cases i <;> rfl

private theorem axes_lift {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B D E F G : Pair R) (u v : Fin 3) :
    f.mapMatrix (axes A B D E F G u v) =
    axes (f.mapMatrix A) (f.mapMatrix B) (f.mapMatrix D)
      (f.mapMatrix E) (f.mapMatrix F) (f.mapMatrix G) u v := by
  fin_cases u <;> fin_cases v <;> first | rfl | exact map_zero _

private theorem rule_eq (a : ℂ) (b : Pattern) (s : ℚ) (A B D E F G : Pair ℂ)
    (u v : Walk.Ray) :
    rule (a • 1) 0 (axisTurns b s A B D E F G) u v =
      if u = v then a • 1 else axisTurns b s A B D E F G u v := by
  by_cases h : rev u = v
  · subst v
    simp [rule, axisTurns, rev]
  · simp [rule, h]

private theorem rule_lift (a : ℂ) (b : Pattern) (s : ℚ) (A B D E F G : Pair ℂ)
    (u v : Walk.Ray) (k l : Fin 2) :
    liftScalar (rule (a • 1) 0 (axisTurns b s A B D E F G) u v k l) =
      (if u = v then liftScalar a • (1 : Pair (PowerSeries (AxisRing ℂ)))
       else (if u.2 then (1 : PowerSeries (AxisRing ℂ)) else raySigns b s u.1) •
        axes (liftScalar.mapMatrix A) (liftScalar.mapMatrix B) (liftScalar.mapMatrix D)
          (liftScalar.mapMatrix E) (liftScalar.mapMatrix F) (liftScalar.mapMatrix G) u.1 v.1) k l := by
  rw [rule_eq, ← axes_lift]
  split
  · by_cases hkl : k = l <;> simp [hkl]
  · cases hu : u.2 <;> simp [axisTurns, hu, sign_lift]

/-- Through degree `N`, nested Laurent projection recovers the walk constant term. -/
theorem through_agrees {N : ℕ} {μ : ℂ} {T : Blocks ℂ} (h : Through N μ T) :
    AgreesThrough N μ (PowerSeries.map nest (LogDet.detSeries (symbol T))) := by
  intro n hn
  rw [← map_logOf _ _ (LogDet.constantCoeff_detSeries _), coeff_map, project_nest]
  have he := (through_iff N μ T).mp h n hn
  rw [coeff_smul, smul_eq_mul, ctLogDet, coeff_mk, coeff_map] at he
  exact he

private theorem step_lift (u : Walk.Ray) (a : ℂ) :
    X * C (nest (AddMonoidAlgebra.single (Walk.step u) a)) =
      (if u.2 then stepWeight 1 u.1 else stepWeight (-1) u.1) * liftScalar a := by
  rw [nest_step, map_mul]
  have mul_swap {R : Type} [CommRing R] (x y z : R) : x * (y * z) = y * x * z := by
    rw [← mul_assoc, mul_comm x]
  refine (mul_swap (X : PowerSeries (AxisRing ℂ))
    (C (axisPhase u.1 (if u.2 then 1 else -1))) (C (embed a))).trans ?_
  cases hu : u.2 <;> rfl

private theorem mapped_entry (T : Blocks ℂ) (i j : State) :
    ((PowerSeries.map nest).mapMatrix
      (1 - (X : PowerSeries (Walk.Laurent ℂ)) • (symbol T).map C)) i j =
      (if i = j then 1 else 0) -
      (if i.1.2 then stepWeight 1 i.1.1 else stepWeight (-1) i.1.1) *
        liftScalar (T i.1 j.1 i.2 j.2) := by
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, symbol, Matrix.of_apply, map_sub,
    map_mul, map_X, map_C, step_lift]
  congr 1
  split <;> simp

private theorem map_detSeries (M : Matrix State State (Walk.Laurent ℂ)) :
    PowerSeries.map nest (LogDet.detSeries M) =
      ((PowerSeries.map nest).mapMatrix (1 - (X : PowerSeries (Walk.Laurent ℂ)) • M.map C)).det :=
  RingHom.map_det (R := PowerSeries (Walk.Laurent ℂ)) (S := PowerSeries (AxisRing ℂ))
    (PowerSeries.map nest) (1 - (X : PowerSeries (Walk.Laurent ℂ)) • M.map C)

/-- The same determinant in the two state orderings, for arbitrary axis matrices. -/
theorem determinant_signed (a : ℂ) (b : Pattern) (s : ℚ) (A B D E F G : Pair ℂ) :
    PowerSeries.map nest
      (LogDet.detSeries (symbol (rule (a • 1) 0 (axisTurns b s A B D E F G)))) =
      (signedRays (C (embed a)) (stepWeight 1) (stepWeight (-1)) (raySigns b s)
        (liftScalar.mapMatrix A) (liftScalar.mapMatrix B) (liftScalar.mapMatrix D)
        (liftScalar.mapMatrix E) (liftScalar.mapMatrix F) (liftScalar.mapMatrix G)).det := by
  rw [map_detSeries, ← Matrix.det_submatrix_equiv_self stateEquiv]
  congr 1
  apply Matrix.ext
  intro i j
  rw [mapped_entry, Matrix.submatrix_apply, signedRays_entry, rule_lift]
  rfl

private theorem lift_scalar (t : ℂ) :
    liftScalar.mapMatrix (t • (1 : Pair ℂ)) = liftScalar t • (1 : Pair (PowerSeries (AxisRing ℂ))) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [h]

theorem determinant_adjugate (a : ℂ) (A B D : Pair ℂ) (b : Pattern) (s : ℚ) :
    PowerSeries.map nest (LogDet.detSeries
      (symbol (rule (a • 1) 0 (axisTurns b s A B D A.adjugate B.adjugate D.adjugate)))) =
      (fourierAdjugate a A B D b s).det := by
  rw [determinant_signed]
  rfl

theorem determinant_scalar (a u v w x y z : ℂ) (b : Pattern) (s : ℚ) :
    PowerSeries.map nest (LogDet.detSeries
      (symbol (rule (a • 1) 0 (axisTurns b s (u • 1) (v • 1) (w • 1) (x • 1) (y • 1) (z • 1))))) =
      (fourierScalar a u v w x y z b s).det := by
  rw [determinant_signed, lift_scalar, lift_scalar, lift_scalar, lift_scalar, lift_scalar, lift_scalar]
  rfl

variable {b : Pattern} {s : ℚ} {N : ℕ}

/-- Transfer the adjugate exclusion to arbitrary scalar straight and reversal weights. -/
theorem Excluded.walk_adjugate (h : Excluded b s N) (hN : 4 ≤ N)
    (a c : ℂ) (A B D : Pair ℂ) (μ : ℂ) :
    ¬ Through N μ (rule (a • 1) (c • 1) (axisTurns b s A B D A.adjugate B.adjugate D.adjugate)) := by
  intro hw
  rw [hw.scalar_reversal hN, zero_smul] at hw
  apply h.adjugate a A B D μ
  rw [← determinant_adjugate]
  exact through_agrees hw

/-- Transfer the six-scalar exclusion to arbitrary scalar straight and reversal weights. -/
theorem Excluded.walk_scalar (h : Excluded b s N) (hN : 4 ≤ N)
    (a c u v w x y z μ : ℂ) :
    ¬ Through N μ (rule (a • 1) (c • 1)
      (axisTurns b s (u • 1) (v • 1) (w • 1) (x • 1) (y • 1) (z • 1))) := by
  intro hw
  rw [hw.scalar_reversal hN, zero_smul] at hw
  apply h.scalar a u v w x y z μ
  rw [← determinant_scalar]
  exact through_agrees hw

end Turns.Axis
end
