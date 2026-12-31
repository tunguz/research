import Turns.ReversalMixedPhaseMoment
import Turns.ReversalMixedPhaseTwistLog
import Turns.ReversalMixedPhaseTwistLift
import Turns.ReversalMixedPhaseTwistSlot
import Turns.ReversalProjectionRows

/-! # The rational moment identity on both inactive faces -/
noncomputable section
namespace Turns.ReversalMixed.Phase
open PowerSeries Turns.Reversal.ProjectionMoments Turns.Projection.Jet
open Pole.Explicit Turns.RepeatDegree

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def scored (m : FaceTwist R⟦X⟧) (B P E Q : R) :=
  let ψ := (C.comp (Scale.cc R)).comp (constantCoeff (R := A R))
  let D := family 1 B 0 0 P E Q
  let L := transpose R (coeff 1 (m.faceLog ψ D))
  2*coeff 2 L - coeff 1 L

theorem scored_eq (m : FaceTwist R⟦X⟧) (B P E Q : R)
    (hm : m = FaceTwist.left R ∨ m = FaceTwist.right R) :
    scored m B P E Q * (1-X)^3 = slot (C B) (C P) (C E) (C Q) X := by
  let ψ := (C.comp (Scale.cc R)).comp (constantCoeff (R := A R))
  let D := family 1 B 0 0 P E Q
  have hU : m.U.val = 1-X ∧ m.V.val = 1 ∨ m.U.val = 1 ∧ m.V.val = 1-X := by
    rcases hm with rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  have h := m.first ψ D X hU (by simp [ψ,D,family]) (by simp [ψ,D,family])
    (by simp [ψ,D,family]) (by simp [ψ,D,family,val,Scale.cc])
  have hB : ψ D.B = C B := by simp [ψ,D,family,val,Scale.cc]
  have hP : ψ D.p = C P := by simp [ψ,D,family,val,Scale.cc]
  have hE : ψ D.E = C E := by simp [ψ,D,family,val,Scale.cc]
  have hQ : ψ D.q = C Q := by simp [ψ,D,family,val,Scale.cc]
  rw [hB,hP,hE,hQ] at h
  apply weightNumerator (C B) (C P) (C E) (C Q) X (transpose R (coeff 1 (m.faceLog ψ D)))
  simpa only [c,map_mul,map_sub,map_pow,map_one,map_add,map_ofNat,
    Face.transpose_X,Face.transpose_CC,Face.transpose_CX] using congrArg (transpose R) h

theorem scored_coeff (m : FaceTwist R⟦X⟧) (B P E Q : R) (n : ℕ) :
    let f := coeff 1 (coeff n (logOf (Pole.graded (family 1 B 0 0 P E Q))))
    coeff n (scored m B P E Q) = score R (m.project (C.comp (Scale.cc R)) 1 f) := by
  dsimp only [scored,FaceTwist.faceLog]
  rw [map_sub,show (2:R⟦X⟧) = C 2 by rw [map_ofNat],coeff_C_mul,
    coeff_transpose,coeff_transpose,coeff_transpose,
    ← m.lift_log (C.comp (Scale.cc R)),FaceTwist.push_coeff,FaceTwist.lower_coeff,
    coeff_transpose,FaceTwist.push_coeff,FaceTwist.lower_coeff]
  rfl

end Turns.ReversalMixed.Phase
