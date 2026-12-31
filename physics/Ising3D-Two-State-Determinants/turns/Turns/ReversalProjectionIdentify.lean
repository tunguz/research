import Turns.ReversalProjectionFaceLift
import Turns.ReversalDecayJet

/-!
# The leading coefficients in the graded sector calculation

The explicit grading, the moment grading and the power of the Laurent
shift are kept separate. With ℓ = ρ = 0 the shift is zero, and the face
computation applies to the entire surviving thermal series.
-/
noncomputable section
namespace Turns.Projection.Jet
open PowerSeries Turns.Reversal.ProjectionMoments Turns.RepeatDegree
open Pole.Explicit Face
variable {k : Type*} [CommRing k] [Algebra ℚ k] (M B p E q : k)

theorem face_identify (m : Face) :
    transpose k (m.push (Scale.cc k) (logOf (Pole.graded (family M B 0 0 p E q)))) =
      m.faceLog (Scale.cc k) (Scale.data M B p E q 0) := by
  let ψ := (Scale.cc k).comp (constantCoeff (R := A k))
  let Δ := family M B 0 0 p E q
  let D := Scale.data M B p E q 0
  rw [faceLog,m.lift_log,m.push_log _ Δ.quotient_good Δ.quotient_constant,
    m.push_log _ D.quotient_good D.quotient_constant]
  have he : transpose k (m.push ψ Δ.quotient) =
      transpose k (m.push (Scale.cc k) D.quotient) := by
    rw [m.transposed_form ψ Δ,m.transposed_form (Scale.cc k) D]
    all_goals simp [ψ,Δ,D,family,val,Scale.cc,Scale.data]
  have eq := congrArg (transpose k) he
  rw [transpose_involution,transpose_involution] at eq
  rw [eq]

theorem origin (N m : ℕ) :
    nonnegative M B 0 0 p E q N m = piece M B 0 0 p E q m 0 N 0 := by
  ext1 n
  rw [coeff_nonnegative,Finset.sum_eq_single (⟨(N,0),0⟩ : Idx)]
  · simp [move]
  · intro i hi hne
    obtain ⟨⟨l,r⟩,j⟩ := i
    simp only [index_iff] at hi
    have h : r+j ≠ 0 := by
      intro hz
      apply hne
      have hr : r = 0 := by omega
      have hj : j = 0 := by omega
      have hl : l = N := by omega
      subst r j l
      rfl
    simp only [move,zero_pow h,zero_mul]
  · simp [index_iff]

theorem piece_coeff (n m : ℕ) :
    coeff n (piece M B 0 0 p E q m 0 m 0) =
      Scale.cc k (active (omegaSeries k⟦X⟧) (xi k⟦X⟧)
        (coeff m (coeff n (logOf (Pole.graded (family M B 0 0 p E q))))) m) := by
  rw [piece,coeff_transpose,Pole.projected,Pole.output,coeff_mk,coeff_transpose]
  change coeff 0 (coeff 0 (active (omegaSeries k⟦X⟧) (xi k⟦X⟧) _ m)) = _
  rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply]; rfl

theorem origin_one :
    nonnegative M B 0 0 p E q 1 1 = jet (Scale.data M B p E q 0) 1 := by
  rw [origin,jet_one,← face_identify]
  ext1 n
  rw [piece_coeff,active_one (((Pole.graded_good _).log (Pole.graded_constant _)) n 1),
    map_neg,coeff_transpose,push_coeff,lower_coeff]

theorem origin_two :
    nonnegative M B 0 0 p E q 2 2 = jet (Scale.data M B p E q 0) 2 := by
  rw [origin,jet_two,← face_identify,← face_identify,← face_identify]
  ext1 n
  rw [piece_coeff,active_two (((Pole.graded_good _).log (Pole.graded_constant _)) n 2)]
  simp only [map_sub,coeff_transpose,push_coeff,lower_coeff]

end Turns.Projection.Jet
