import Turns.ReversalFiniteIdentify

/-! # Sharing ordinary rows across lifts of one nonzero residue -/
namespace Turns.Reversal.Conv

theorem written_of_residue {q q' : ℤ} {n : ℕ}
    (he : ((-q)%3).toNat = ((-q')%3).toNat)
    (ht : Residue.target q n = Residue.target q' n) :
    written q n (archive n) = written q' n (archive n) := by
  have hl : putMono q = putMono q' := by
    funext a b r d e g h i c
    rw [putMono, putMono, terms, terms, he]
  rw [written, written, ht, putRow, putRow, hl]

theorem compare_of_residue {q q' : ℤ} {n : ℕ} {f g : List Input}
    (he : ((-q)%3).toNat = ((-q')%3).toNat)
    (ht : Residue.target q n = Residue.target q' n)
    (hf : f = g)
    (h : Conv.compare (n / Residue.rootExponent n) (written q' n (archive n)) g = true) :
    Conv.compare (n / Residue.rootExponent n) (written q n (archive n)) f = true := by
  rw [written_of_residue he ht,hf]
  exact h

end Turns.Reversal.Conv
