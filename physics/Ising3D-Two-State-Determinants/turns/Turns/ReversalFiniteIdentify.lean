import Turns.ReversalFiniteEncode
import Turns.ReversalFiniteArchive
import Turns.ReversalFiniteCompare

/-! # Identifying the substituted generators with the archive -/
noncomputable section
namespace Turns.Reversal.Conv
open Poles.Finite

def reducedArchive (q : ℤ) (n : ℕ) := evaluate (n / Residue.rootExponent n)
  (written q n (archive n)).flatten

theorem archive_reduced_eq {R : ℕ → Poly} (ha : ArchiveRows R)
    (h18 : R 18 = polynomial F18) (h22 : R 22 = polynomial F22)
    {q : ℤ} {n : ℕ} (hn : n ∈ Poles.validRows q) :
    reducedArchive q n = Poles.reducedRow R q n := by
  have hv : n / Residue.rootExponent n ≤ 32 ∧ 2 ∣ n / Residue.rootExponent n := by
    simp only [Poles.validRows,Set.mem_ofPred_eq] at hn
    split at hn <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hn <;>
      unfold Residue.rootExponent <;> split <;> omega
  rw [Poles.reducedRow, archive_eq ha h18 h22 hn, reducedArchive]
  simp only [written, List.flatten_cons, List.cons_append, List.nil_append]
  change ep _ _ + evaluate _ _ = _
  rw [putRow_value hv.1 _ _ (archive_weight hn), target_value _ hv.2]
  ring

theorem fromBuckets {m : ℕ} [NeZero m] (w : ℕ) (a : List Input)
    (b : Fin m → Input) (h : a.length = m) :
    (Pieces.mk w (fun i : Fin m => a.getD i.val []) b).left = evaluate w a.flatten := by
  subst m
  have he (i : Fin a.length) : a.getD i.val [] = a.get i := by simp [List.getD, i.isLt]
  simp only [Pieces.left,he,evaluate,List.map_flatten,List.sum_flatten,List.map_map]
  rw [← List.sum_ofFn]
  symm
  conv => lhs; arg 1; arg 2; rw [← List.ofFn_get a]
  rw [List.map_ofFn]
  rfl

theorem checked_entry {m : ℕ} [NeZero m] (q : ℤ) (n : ℕ)
    (a : List Input) (b : Fin m → Input) (h : a.length = m)
    (hc : Conv.compare (n / Residue.rootExponent n) (written q n (archive n)) a = true) :
    (Pieces.mk (n / Residue.rootExponent n) (fun i : Fin m => a.getD i.val []) b).left =
      reducedArchive q n := by
  rw [fromBuckets _ _ _ h]
  exact (compare_sound hc).symm

end Turns.Reversal.Conv
