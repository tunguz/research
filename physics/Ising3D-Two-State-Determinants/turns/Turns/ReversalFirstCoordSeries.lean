import Turns.ReversalFirstAlgebra
import Turns.CycleTransformDet

/-!
# First pole determinant as a formal series with Laurent coefficients

The entries are formal series in t and Laurent polynomials in the three
phases. Multiplication by the signed ray matrix commutes with the change
to the axis indexing. All identities hold over any commutative coefficient
ring, in particular over each quotient by a precision ideal.
-/

noncomputable section
namespace Turns.ReversalFirst

open Matrix CyclicAlgebra CycleSeries
open CyclicReduction (stateIndex)
variable {R : Type*} [CommRing R]

theorem transfer_formal (δ : R) (A B C : Walk.Mat R) (hK : A - C = !![1,0;0,δ])
    (r s : Walk.Ray) (l m : Fin 2) :
    transfer δ (couple C B) (stateIndex (r,l)) (stateIndex (s,m)) =
      Walk.rule A C (fun _ _ => B) r s l m := by
  rw [sub_eq_iff_eq_add.mp hK]
  rcases r with ⟨i,p⟩
  rcases s with ⟨j,q⟩
  by_cases h : i = j
  · subst j
    cases p <;> cases q <;> fin_cases l <;> fin_cases m <;>
      simp [transfer, diagStraight, couple, stateIndex, Walk.rule, Walk.rev]
  · fin_cases l <;> fin_cases m <;>
      simp [transfer, diagStraight, couple, D_apply, stateIndex, Walk.rule, Walk.rev, h]

theorem det_reindex (δ : R) (A B C : Walk.Mat R) (hK : A - C = !![1,0;0,δ]) :
    LogDet.detSeries (Walk.symbol (Walk.rule A C (fun _ _ => B))) =
      det (1 - diagonal (phase R ∘ ray) *
        (lift R).mapMatrix (transfer δ (couple C B))) := by
  rw [← det_submatrix_equiv_self stateIndex, LogDet.detSeries]
  congr 1
  ext ⟨r,l⟩ ⟨s,m⟩ : 1
  rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, diagonal_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply, transfer_formal δ A B C hK, Matrix.one_apply,
    Matrix.one_apply, Function.comp_apply, phase_mul_lift]
  simp only [Equiv.apply_eq_iff_eq]
  fin_cases l <;> rfl

theorem det_series (δ h : R) (A B C : Walk.Mat R) (hK : A - C = !![1,0;0,δ]) (X : Full R)
    (hu : IsUnit (1 - U₀ h * couple C B).det)
    (ht : transform (U₀ h) (couple C B) = X) :
    LogDet.detSeries (Walk.symbol (Walk.rule A C (fun _ _ => B))) =
      Precision.straight (diagStraight δ) ray * remaining δ h (couple C B) X := by
  have hi := hu.map (lift R)
  rw [RingHom.map_det, map_sub, map_one, map_mul, map_U₀] at hi
  have he := congrArg (lift R).mapMatrix ht
  rw [map_transform _ hu, map_U₀] at he
  rw [ReversalFirst.det_reindex δ A B C hK, factor_matrix, det_mul, det_diagonal, det_one_sub_mul_comm,
    proj_mul δ h, det_factor hi, he, remaining, RingHom.map_det,
    map_sub, map_one, map_mul, map_U₀]
  simp only [Precision.straight, phase_mul_lift]

end Turns.ReversalFirst
