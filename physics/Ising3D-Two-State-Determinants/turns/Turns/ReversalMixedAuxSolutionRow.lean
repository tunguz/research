import Turns.ReversalMixedAuxSolutionRowSpecialize

/-! # The exact one-axis series before specializing η and ℓ -/

noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Turns.Reversal.ProjectionMoments
open Turns.RepeatDegree Projection.Jet Projection.Mixed
open Pole.Explicit
variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem pure_parameter (B P Q : R) (a l : ℕ) :
    row 1 B P 1 Q 1 (a,l,0) =
      slice l (slice a (nonnegative 1 (C (C B)) 0 (C X) (X*C (C P)) X (X*C (C Q)) (a+l) 1)) := by
  let ψ := PowerSeries.map (PowerSeries.map (constantCoeff (R := R)))
  have he : PowerSeries.map ψ (packed 1 B P 1 Q (a+l) 1) =
      nonnegative 1 (C (C B)) 0 (C X) (X*C (C P)) X (X*C (C Q)) (a+l) 1 := by
    rw [packed,origin_map]
    simp [ψ]
  rw [← he]
  ext1 n
  simp only [Nat.add_zero,row,slice_coeff,coeff_map,ψ,coeff_zero_eq_constantCoeff_apply]

theorem origin_parameter (M B l p E q : R) (N m : ℕ) :
    nonnegative M B 0 l p E q N m = piece M B 0 l p E q m 0 N 0 := by
  ext1 n
  rw [coeff_nonnegative,Finset.sum_eq_single (⟨(N,0),0⟩ : Idx)]
  · simp [move]
  · intro i hi hne
    obtain ⟨⟨t,r⟩,j⟩ := i
    simp only [index_iff] at hi
    have h : r+j ≠ 0 := by
      intro hz
      apply hne
      have hr : r = 0 := by omega
      have hj : j = 0 := by omega
      have ht : t = N := by omega
      subst r j t
      rfl
    simp only [move,zero_pow h,zero_mul]
  · simp [index_iff]

theorem row_axis (B P Q : R) (a l n : ℕ) :
    coeff n (row 1 B P 1 Q 1 (a,l,0)) =
      coeff l (coeff a (project (coeff (a+l) (coeff n (logOf (rawTensor B P Q)))))) := by
  rw [pure_parameter,origin_parameter,slice_coeff,slice_coeff,
    piece,coeff_transpose,Pole.projected,Pole.output,coeff_mk,coeff_transpose]
  rw [← reduced_tensor,twice,sm,log_map _ _ (Pole.graded_constant _),coeff_map,sm,coeff_map,
    ← first_projection]
  simp only [Scale.cc,RingHom.comp_apply,← coeff_zero_eq_constantCoeff_apply]
  rfl

end Turns.ReversalMixed.Axis
