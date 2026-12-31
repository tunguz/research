import Turns.CycleTransformMap
import Turns.PrecisionDerivative

/-!
# The actual normalized determinant in the series ring

Deleting signed straight stretches and removing the constant run matrix
both work over an arbitrary commutative base. Every inverse used here has
an explicit inverse law in that ring. This allows the same factorization
after reduction at any finite precision.
-/

noncomputable section
namespace Turns.CycleSeries
open CyclicAlgebra Matrix PowerSeries
open CyclicReduction (stateIndex)

variable {R : Type*} [CommRing R]

abbrev Signed := Label × Bool

def ray (p : Signed) : Walk.Ray := (Sum.elim id id p.1, p.2)
def diagStraight (δ : R) (p : Signed) : R := Sum.elim (fun _ => 1) (fun _ => δ) p.1

private theorem H_apply (i j : Axis) : (H : Block R) i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [H]

private theorem K_apply (i j : Axis) :
    (K : Block R) i j = if i = j then 0 else if j = i + 1 then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [K]

def transfer (δ : R) (A : Full R) : Matrix Signed Signed R :=
  Matrix.of fun i j => (if i = j then diagStraight δ i else 0) + A i.1 j.1

theorem transfer_rule (δ a b u v c d : R) (r s : Walk.Ray) (l m : Fin 2) :
    transfer δ (M a b u v c d) (stateIndex (r,l)) (stateIndex (s,m)) =
      rule δ a b u v c d r s l m := by
  rcases r with ⟨i,p⟩
  rcases s with ⟨j,q⟩
  by_cases hj : i = j
  · subst j
    cases p <;> cases q <;> fin_cases l <;> fin_cases m <;>
      simp [transfer, diagStraight, M, stateIndex, rule, Walk.rule, Walk.rev]
  · by_cases hj' : j = i + 1 <;> fin_cases l <;> fin_cases m <;>
      simp [transfer, diagStraight, M, D, H_apply, K_apply, stateIndex,
        rule, Walk.rule, Walk.rev, Walk.cyclicTurns, hj, hj']

theorem phase_mul_lift (r : Walk.Ray) (x : R) :
    phase R r * lift R x = X * C (AddMonoidAlgebra.single (Walk.step r) x) := by
  rw [phase, lift_eq, mul_assoc, ← map_mul, AddMonoidAlgebra.single_mul_single,
    add_zero, one_mul]

/-- Replace the state/ray order in the walk determinant by the axis-sign order. -/
theorem det_reindex (δ a b u v c d : R) :
    LogDet.detSeries (Walk.symbol (rule δ a b u v c d)) =
      det (1 - diagonal (phase R ∘ ray) *
        (lift R).mapMatrix (transfer δ (M a b u v c d))) := by
  rw [← det_submatrix_equiv_self stateIndex, LogDet.detSeries]
  congr 1
  ext ⟨r,l⟩ ⟨s,m⟩ : 1
  rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, diagonal_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply, transfer_rule, Matrix.one_apply,
    Matrix.one_apply, Function.comp_apply, phase_mul_lift]
  simp only [Equiv.apply_eq_iff_eq]
  fin_cases l <;> rfl

def rayMat (δ : R) (A : Full R) : Matrix Signed Label (S R) :=
  Matrix.of fun p j => rayRun (diagStraight δ p) (ray p) * lift R (A p.1 j)

def proj (R : Type*) [CommRing R] : Matrix Label Signed (S R) :=
  Matrix.of fun i p => if i = p.1 then 1 else 0

theorem one_sub_mul_rayRun (a : R) (r : Walk.Ray) :
    (1 - phase R r * lift R a) * rayRun a r = phase R r := by
  rw [rayRun, mul_left_comm, mul_invOfUnit _ 1 (by simp [phase]), mul_one]

theorem factor_matrix (δ : R) (A : Full R) :
    1 - diagonal (phase R ∘ ray) * (lift R).mapMatrix (transfer δ A) =
      diagonal (fun p => 1 - phase R (ray p) * lift R (diagStraight δ p)) *
        (1 - rayMat δ A * proj R) := by
  ext i j : 1
  rw [Matrix.sub_apply, diagonal_mul, diagonal_mul, Matrix.sub_apply, Matrix.mul_apply]
  simp [transfer, rayMat, proj, Matrix.one_apply]
  rw [mul_sub, ← mul_assoc, one_sub_mul_rayRun]
  split <;> simp
  ring

theorem proj_mul (δ h : R) (A : Full R) :
    proj R * rayMat δ A =
      (U₀ (lift R h) + diagonal (g δ h)) * (lift R).mapMatrix A := by
  have hm : U₀ (lift R h) = diagonal
      (Sum.elim (fun _ => -1) (fun _ => lift R h) : Label → S R) := by
    unfold U₀
    rw [smul_one_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_neg,
      Matrix.fromBlocks_diagonal]
  rw [hm, Matrix.diagonal_add]
  ext i j : 1
  rw [diagonal_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  cases i <;>
    simp [proj, rayMat, g, runs, ray, diagStraight, add_mul]

/-- The factor containing the transformed, sign-compressed matrix and
the determinant of the length-independent change of variables. -/
def remaining (δ h : R) (B A : Full R) : S R :=
  (1 - diagonal (g δ h) * (lift R).mapMatrix A).det * lift R (1 - U₀ h * B).det

theorem det_series (δ h a b u v c d : R) (A : Full R)
    (hu : IsUnit (1 - U₀ h * M a b u v c d).det)
    (ht : transform (U₀ h) (M a b u v c d) = A) :
    LogDet.detSeries (Walk.symbol (rule δ a b u v c d)) =
      Precision.straight (diagStraight δ) ray * remaining δ h (M a b u v c d) A := by
  have hi := hu.map (lift R)
  rw [RingHom.map_det, map_sub, map_one, map_mul, map_U₀] at hi
  have he := congrArg (lift R).mapMatrix ht
  rw [map_transform _ hu, map_U₀] at he
  rw [det_reindex, factor_matrix, det_mul, det_diagonal, det_one_sub_mul_comm,
    proj_mul δ h, det_factor hi, he, remaining, RingHom.map_det,
    map_sub, map_one, map_mul, map_U₀]
  simp only [Precision.straight, phase_mul_lift]

end Turns.CycleSeries
