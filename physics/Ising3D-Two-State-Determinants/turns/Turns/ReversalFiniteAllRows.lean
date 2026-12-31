import Turns.ReversalFiniteRows
import Turns.ReversalFiniteLinkQ0
import Turns.ReversalFiniteLinkQ2
import Turns.ReversalFiniteLinkQ4
import Turns.ReversalFiniteLinkQ5
import Turns.ReversalFiniteLinkQ7
import Turns.ReversalFiniteLinkQ8
import Turns.ReversalFiniteLinkQN8

/-! # Coefficient identities for all seven normalized multipliers -/

namespace Turns.Reversal.Conv
open Poles.Finite

theorem link_table : ∀ q ∈ ([-8,2,4,5,7,8,0] : List ℤ), Link q := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact QN8.link
  · exact Q2.link
  · exact Q4.link
  · exact Q5.link
  · exact Q7.link
  · exact Q8.link
  · exact Q0.link

theorem archive_transcription {R : ℕ → Poly} (ha : ArchiveRows R)
    (h18 : R 18 = polynomial F18) (h22 : R 22 = polynomial F22) :
    Transcription R := transcription_of_link ha h18 h22 link_table

end Turns.Reversal.Conv
