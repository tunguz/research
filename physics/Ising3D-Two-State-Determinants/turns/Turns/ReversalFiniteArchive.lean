import Turns.ReversalWalkExtra
import Turns.Pressure22Trim

/-!
# Unsubstituted rows for the primary reversal checks

The fourth row is small enough for a direct expansion. The other
table entries are the same literals used for the individual row proofs.
-/

namespace Turns.Reversal.Conv
open Poles Poles.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def F4 : List ℕ :=
  [0x10000000080, 0x10000001000, 0x10000008800, 0x20000100040, 0x10000100800, 0x20000200000, 0x20080000000, 0x21000000000]

def archive : ℕ → List ℕ
  | 4 => F4
  | 8 => F8
  | 10 => F10
  | 12 => F12
  | 14 => F14
  | 16 => F16
  | 18 => F18
  | 20 => F20
  | 22 => F22
  | 24 => F24
  | 30 => F30
  | _ => []

theorem fourth_eq_archive : Poles.fourth = Poles.Finite.polynomial F4 := by
  norm_num [Poles.fourth, F4, polynomial, decode, mono]
  rw [Poles.Finite.two]
  ring

private theorem archive_cases {q : ℤ} {n : ℕ} (hn : n ∈ Poles.validRows q) :
    n = 4 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 ∨
    n = 24 ∨ n = 30 := by
  simp only [validRows, Set.mem_ofPred_eq] at hn
  split at hn <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn <;> omega

theorem archive_eq {R : ℕ → Poles.Poly} (ha : Poles.Finite.ArchiveRows R)
    (h18 : R 18 = Poles.Finite.polynomial Poles.Finite.F18)
    (h22 : R 22 = Poles.Finite.polynomial Poles.Finite.F22)
    {q : ℤ} {n : ℕ} (hn : n ∈ Poles.validRows q) :
    Poles.row R n = Poles.Finite.polynomial (archive n) := by
  rcases archive_cases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fourth_eq_archive
  · exact ha.row8
  · exact ha.row10
  · exact ha.row12
  · exact ha.row14
  · exact ha.row16
  · exact h18
  · exact ha.row20
  · exact h22
  · exact ha.row24
  · exact ha.row30

theorem archive_weight {q : ℤ} {n : ℕ} (hn : n ∈ Poles.validRows q) :
    (archive n).all (fun x => Poles.Finite.decode Poles.Finite.deg x ==
      n / Residue.rootExponent n) = true := by
  rcases archive_cases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

end Turns.Reversal.Conv
