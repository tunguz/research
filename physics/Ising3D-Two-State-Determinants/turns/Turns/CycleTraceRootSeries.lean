import Turns.CycleTraceRootWord
import Turns.CycleTransformDefs

/-!
# Threefold symmetry on the actual cubic rays

The power series variable counts bonds. The rotation acts only on the
three exponents of each Laurent monomial and fixes the zero displacement.
The identities below are valid over every commutative coefficient ring,
including quotients at fixed adic precision.
-/

noncomputable section
namespace Turns.CycleTraceRoot

open CyclicAlgebra Matrix PowerSeries
open CycleSeries (S g phase lift rayRun runs)

variable {R : Type*} [CommRing R]

def site (j : Axis) : Walk.Site ≃+ Walk.Site where
  toFun x i := x (i-j)
  invFun x i := x (i+j)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl

theorem site_step (j i : Axis) (b : Bool) :
    site j (Walk.step (i,b)) = Walk.step (i+j,b) := by
  funext k
  change Walk.step (i,b) (k-j) = _
  simp [Walk.step, sub_eq_iff_eq_add]

def rotateS (R : Type*) [CommRing R] (j : Axis) : S R →+* S R :=
  PowerSeries.map (AddMonoidAlgebra.mapDomainRingHom R (site j).toAddMonoidHom)

def CT (R : Type*) [CommRing R] (i : ℕ) : S R →+ R where
  toFun x := (coeff i x).coeff 0
  map_zero' := by simp
  map_add' x y := by simp

theorem CT_rotateS (i : ℕ) (j : Axis) (x : S R) :
    CT R i (rotateS R j x) = CT R i x := by
  change (coeff i (rotateS R j x)).coeff 0 = (coeff i x).coeff 0
  rw [rotateS, coeff_map]
  change ((AddMonoidAlgebra.mapDomainRingEquiv R (site j)) (coeff i x)).coeff 0 = _
  rw [AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
  change (coeff i x).coeff ((site j).symm 0) = _
  rw [map_zero]

theorem rotateS_lift (j : Axis) (x : R) : rotateS R j (lift R x) = lift R x := by
  rw [rotateS, lift, RingHom.comp_apply, PowerSeries.map_C]
  congr 1
  exact DFunLike.congr_fun (AddMonoidAlgebra.mapDomainRingHom_comp_algebraMap
    (R := R) (A := R) (site j).toAddMonoidHom) x

theorem rotateS_phase (j i : Axis) (b : Bool) :
    rotateS R j (phase R (i,b)) = phase R (i+j,b) := by
  rw [rotateS, phase, map_mul, map_X, PowerSeries.map_C,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  change X * C (AddMonoidAlgebra.single (site j (Walk.step (i,b))) (1 : R)) = _
  rw [site_step]
  rfl

theorem rotateS_rayRun (j i : Axis) (b : Bool) (x : R) :
    rotateS R j (rayRun x (i,b)) = rayRun x (i+j,b) := by
  rw [rayRun, rayRun, map_mul, rotateS_phase]
  congr 1
  refine left_inv_eq_right_inv ?_ (mul_invOfUnit _ 1 (by simp [phase]))
  rw [show 1 - phase R (i+j,b) * lift R x = rotateS R j (1 - phase R (i,b) * lift R x) by
        rw [map_sub, map_one, map_mul, rotateS_phase, rotateS_lift],
      ← map_mul, invOfUnit_mul _ 1 (by simp [phase]), map_one]

theorem rotateS_g (δ h : R) (j : Axis) (i : State) :
    g δ h (rotate j i) = rotateS R j (g δ h i) := by
  cases i <;> simp [g, rotate, runs, rotateS_rayRun, rotateS_lift]

theorem rotateS_d (j : Axis) (x : S R) :
    d⁄dX (rotateS R j x) = rotateS R j (d⁄dX x) := by
  apply PowerSeries.ext
  intro n
  simp only [rotateS, coeff_derivative, coeff_map, map_mul, map_add, map_natCast, map_one]

theorem rotateS_M (a b u v c d : R) (j : Axis) (i k : State) :
    (lift R).mapMatrix (M a b u v c d) (rotate j i) (rotate j k) =
      rotateS R j ((lift R).mapMatrix (M a b u v c d) i k) := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, rotate_M, rotateS_lift]

theorem pointed_ct (δ h a b u v c d : R) (n i : ℕ) :
    (coeff i (CycleSeries.pointed δ h (M a b u v c d) n)).coeff 0 =
      3 * ∑ w : Root n, (coeff i (pointed (g δ h) (fun l => d⁄dX (g δ h l))
        ((lift R).mapMatrix (M a b u v c d)) w.val)).coeff 0 := by
  exact trace_pointed_equivariant (g δ h) (fun l => d⁄dX (g δ h l))
    ((lift R).mapMatrix (M a b u v c d)) n (CT R i) (rotateS R)
    (CT_rotateS i) (rotateS_g δ h) (by intro j l; rw [rotateS_g, rotateS_d])
    (rotateS_M a b u v c d)

theorem pointed_X_ct (δ h a b u v c d : R) (n i : ℕ) :
    (coeff i (X * CycleSeries.pointed δ h (M a b u v c d) n)).coeff 0 =
      3 * ∑ w : Root n, (coeff i (pointed (g δ h) (fun l => X * d⁄dX (g δ h l))
        ((lift R).mapMatrix (M a b u v c d)) w.val)).coeff 0 := by
  have hd (j : Axis) (l : State) :
      X * d⁄dX (g δ h (rotate j l)) = rotateS R j (X * d⁄dX (g δ h l)) := by
    rw [rotateS_g, rotateS_d, map_mul]
    simp only [rotateS, map_X]
  have hX := trace_pointed_equivariant (g δ h) ((X : S R) • (fun l => d⁄dX (g δ h l)))
    ((lift R).mapMatrix (M a b u v c d)) n (CT R i) (rotateS R)
    (CT_rotateS i) (rotateS_g δ h) hd (rotateS_M a b u v c d)
  rw [diagonal_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul] at hX
  exact hX

end Turns.CycleTraceRoot
