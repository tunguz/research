import Turns.ReversalFiniteIdentify
import Turns.ReversalFiniteMembership

/-! # From the archived ternary traces to the seven coefficient tables -/
noncomputable section
namespace Turns.Reversal.Conv
open Poles.Finite

def Link (q : ℤ) := table q = (orders q).map (reducedArchive q)

theorem transcription_of_link {R : ℕ → Poly}
    (ha : ArchiveRows R) (h18 : R 18 = polynomial F18) (h22 : R 22 = polynomial F22)
    (hl : ∀ q ∈ ([-8,2,4,5,7,8,0] : List ℤ), Link q) : Transcription R := by
  intro q hq
  refine (hl q hq).trans (List.map_congr_left ?_)
  intro n hn
  exact archive_reduced_eq ha h18 h22 (q := q) hn

end Turns.Reversal.Conv
