import Turns.ReversalFiniteQ0
import Turns.ReversalFiniteQN8
import Turns.ReversalFiniteQ2
import Turns.ReversalFiniteQ4
import Turns.ReversalFiniteQ5
import Turns.ReversalFiniteQ7
import Turns.ReversalFiniteQ8
import Turns.ReversalFiniteTarget
import Turns.Pressure22Trim

/-!
# The reduced uniform tables

The table contains only the left factors in the seven homogeneous
identities of weight 32. Its identification with substituted trace
polynomials is a separate requirement from checking the identities.
-/

noncomputable section
namespace Turns.Reversal.Conv

def orders (q : ℤ) : List ℕ :=
  if q = 0 then [12,18,8,24,10,30,14,16,20,22]
  else [4,12,18,8,24,10,30,14,16,20,22]

def table (q : ℤ) : List Poly :=
  if q = -8 then QN8.rows.map Pieces.left
  else if q = 2 then Q2.rows.map Pieces.left
  else if q = 4 then Q4.rows.map Pieces.left
  else if q = 5 then Q5.rows.map Pieces.left
  else if q = 7 then Q7.rows.map Pieces.left
  else if q = 8 then Q8.rows.map Pieces.left
  else if q = 0 then Q0.rows.map Pieces.left
  else []

def Transcription (R : ℕ → Poly) : Prop :=
  ∀ q ∈ ([-8,2,4,5,7,8,0] : List ℤ), table q = (orders q).map (Poles.reducedRow R q)

def rowIdeal (q : ℤ) : Ideal Poly := Ideal.span {p | p ∈ table q}

theorem checked_membership (q : ℤ) {n : ℕ} [NeZero n] (L : List (Pieces n)) (pole : Bool)
    (hp : pole = decide (q = 0))
    (hl : table q = L.map Pieces.left)
    (hc : ∀ s, check (part (targetPieces n pole :: L) s) = true) :
    Poles.target q ∈ rowIdeal q := by
  have hm := membership (targetPieces n pole) L (rowIdeal q) hc (fun e he => by
    apply Ideal.subset_span
    change e.left ∈ table q
    rw [hl]
    exact List.mem_map_of_mem he)
  rw [targetPieces_value, hp] at hm
  simpa only [Poles.target, decide_eq_true_eq] using hm

theorem Transcription.reduced {R : ℕ → Poly} (h : Transcription R)
    (hm : ∀ q ∈ ([-8,2,4,5,7,8,0] : List ℤ), Poles.target q ∈ rowIdeal q) :
    Poles.ReducedPrimary R := by
  intro q hq
  refine Ideal.span_mono ?_ (hm q hq)
  intro p hp
  change p ∈ table q at hp
  rw [h q hq] at hp
  exact List.mem_map.mp hp

end Turns.Reversal.Conv
