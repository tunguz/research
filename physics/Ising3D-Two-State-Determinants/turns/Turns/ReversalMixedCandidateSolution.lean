import Turns.ReversalMixedBranchLift
import Turns.ReversalMixedCandidateLimit
import Turns.ReversalMixedCoeffBranch
import Turns.ReversalMixedMatchCandidate

/-!
# Both factorizations solve the mixed principal equations

Polynomiality in each deformation degree gives decay after evaluating
the entire branch. This is used separately in the two active sectors.
The group test then annihilates the evaluated principal coefficients.
-/
noncomputable section
namespace Turns.ReversalMixed.Match

open Reversal.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [CompleteSpace K] {j : Bool} {E r l B P Q : integers K}

theorem Lift.solution (h₃ : ‖(3:K)‖ < 1) (D : Lift j E r l B P Q)
    (hE : E ≠ 0) (he : residue E = 0) (hr : residue r = 0) (hl : residue l = 0)
    (hb : residue B = 1) :
    Implicit.Solution (readings K h₃) E r l (Q-1) (P-2) (B-1) := by
  apply candidate h₃ E r l P Q B hE he hr hl hb D.total (fun m _ => D.rows m)
  intro m hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  exact D.total_decay m fun n =>
    CandidateFactors.branch_integral (integers K).subtype (integers K).subtype_injective
      D.Bb D.Pp D.Qq D.E' D.r' D.l' j D.k D.h D.hb D.he D.hh D.hk m n (by omega) (by omega)

theorem candidate_solution (h₃ : ‖(3:K)‖ < 1) {u : integers K}
    (hu : residue u = 1) (he : 2*E = u*(u-1)) (hE : E ≠ 0) (he₀ : residue E = 0)
    (hr : residue r = 0) (hl : residue l = 0) (hc : Candidate j u r P Q B) :
    Implicit.Solution (readings K h₃) E r l (Q-1) (P-2) (B-1) := by
  let _ := residue_char h₃
  obtain ⟨D⟩ := BranchLift.exists_lift h₃ hu he he₀ hr hl hc
  exact D.solution h₃ hE he₀ hr hl (hc.residues residue hu hr).2.2

end Turns.ReversalMixed.Match
