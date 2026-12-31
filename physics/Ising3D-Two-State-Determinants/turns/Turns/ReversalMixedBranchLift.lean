import Turns.ReversalMixedBranchLiftSeries
import Turns.ReversalMixedCandidateLift
import Turns.ReversalMixedMatchEval

/-!
# Specializing the branch at its common scale

A largest-norm element of the three perturbations divides each of them.
All are in the open unit ball, so the evaluation homomorphism is defined
on the entire integral formal series ring. The special root is identified
using a unit difference quotient, without dividing by any perturbation.
-/
noncomputable section
namespace Turns.ReversalMixed.BranchLift
open Reversal.Poles PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem scale {E r l : integers K} (he : residue E = 0) (hr : residue r = 0) (hl : residue l = 0) :
    ∃ t : integers K, residue t = 0 ∧ t ∣ E ∧ t ∣ r ∧ t ∣ l := by
  rcases ValuationRing.dvd_total E r with h | h
  · rcases ValuationRing.dvd_total E l with h' | h'
    · exact ⟨E,he,dvd_rfl,h,h'⟩
    · exact ⟨l,hl,h',dvd_trans h' h,dvd_rfl⟩
  · rcases ValuationRing.dvd_total r l with h' | h'
    · exact ⟨r,hr,h,dvd_rfl,h'⟩
    · exact ⟨l,hl,dvd_trans h' h,h',dvd_rfl⟩

variable [CompleteSpace K]

theorem exists_lift (h₃ : ‖(3:K)‖ < 1) {u E ρ ℓ P Q B : integers K} {j : Bool}
    (hu : residue u = 1) (he : 2*E = u*(u-1)) (he₀ : residue E = 0)
    (hr : residue ρ = 0) (hl : residue ℓ = 0) (hc : Candidate j u ρ P Q B) :
    Nonempty (Match.Lift j E ρ ℓ B P Q) := by
  obtain ⟨t,ht,⟨E',hE⟩,⟨r',hr'⟩,⟨l',hl'⟩⟩ := scale he₀ hr hl
  have h₂ : IsUnit (2:integers K) := IsUnit.of_mul_eq_one _ (Match.half_eq h₃)
  obtain ⟨Bb,Pp,Qq,k,h,H,hek,hh,hk⟩ := formal j E' r' h₂
  have heval := specialize (Match.eval t ht) (Match.eval_C t ht) H
  have hroot := root_specialize residue unit_lift (Match.eval t ht) (Match.eval_C t ht)
    (by rw [Match.eval_X]; exact ht) hu (by rw [Match.eval_X, ← hE]; exact he) hk hek
  rw [hroot, Match.eval_X, ← hr'] at heval
  obtain ⟨hB,hP,hQ⟩ := unique (unit_lift u (hu.symm ▸ one_ne_zero)) h₂ heval hc
  refine ⟨t,E',r',l',Match.eval t ht,Bb,Pp,Qq,k,h,(valnorm_lt t).mp ht,
    hE,hr',hl',hB,hP,hQ,Match.eval_C t ht,Match.eval_sum' t ht,?_,hek,hh,hk⟩
  refine ⟨?_,?_,H.b⟩
  · apply (IsUnit.of_mul_eq_one _ hh).mul_left_cancel
    linear_combination Pp*hek + (k-1)*H.p
  · linear_combination Qq*hek + (k-1)*H.q

end Turns.ReversalMixed.BranchLift
