import Turns.ReversalFiniteMembership
import Turns.ReversalFiniteQN8Proof
import Turns.ReversalFiniteQ2Proof
import Turns.ReversalFiniteQ4Proof
import Turns.ReversalFiniteQ5Proof
import Turns.ReversalFiniteQ7Proof
import Turns.ReversalFiniteQ8Proof
import Turns.ReversalFiniteQ0Proof

/-!
# Seven ideal memberships at three

These are identities of polynomials over the field of three elements,
verified by multiplication. The six unit cases use eleven rows through
order 30 and give the monomial Z^16. With the pole residue the degree-four
row is omitted and the remaining ten rows give H^8. No degree-26 or
degree-28 pressure value is needed.

ReversalFiniteQ0Proof combines eight blocks. Each other proof combines
48 blocks, further partitioning the largest ones by the exponent of h
modulo three. The packed integer products are checked by the kernel.
The final implication separates the finite identities from the
transcription of the input rows.
-/
noncomputable section
namespace Turns.Reversal.Conv

private theorem refined_unit (q : ℤ) (L : List (Pieces 48)) (hq : q ≠ 0)
    (hl : table q = L.map Pieces.left)
    (hc : ∀ s, total (part (targetPieces 48 false :: L) s) = 0) :
    Poles.target q ∈ rowIdeal q := by
  have hm := refined_membership (targetPieces 48 false) L (rowIdeal q) hc (fun e he => by
    apply Ideal.subset_span
    change e.left ∈ table q
    rw [hl]
    exact List.mem_map_of_mem he)
  rw [targetPieces_value] at hm
  simpa only [Poles.target, ite_eq_right hq, Bool.false_eq_true, ite_false] using hm

theorem primary_table : ∀ q ∈ ([-8,2,4,5,7,8,0] : List ℤ), Poles.target q ∈ rowIdeal q := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact refined_unit _ QN8.rows (by decide) rfl QN8.complete
  · exact refined_unit _ Q2.rows (by decide) rfl Q2.complete
  · exact refined_unit _ Q4.rows (by decide) rfl Q4.complete
  · exact refined_unit _ Q5.rows (by decide) rfl Q5.complete
  · exact refined_unit _ Q7.rows (by decide) rfl Q7.complete
  · exact refined_unit _ Q8.rows (by decide) rfl Q8.complete
  · exact checked_membership _ Q0.rows true (by decide) rfl Q0.complete

theorem Transcription.primary {R : ℕ → Poly} (h : Transcription R) : Poles.Primary R :=
  (h.reduced primary_table).primary

end Turns.Reversal.Conv
