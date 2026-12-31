import Turns.CycleResidueFinal
import Turns.CycleFiniteResults
import Turns.CycleRowOrbitSix
import Turns.CycleRowOrbitNine
import Turns.CycleRowCheck4
import Turns.CycleRowCheck8
import Turns.CycleRowCheck12
import Turns.CycleRowCheck24
import Turns.CycleResidueNine

/-!
# Cyclic exclusion using only the rows needed for the certificates

Orders sixteen, twenty and twenty-two are unused in the ideal memberships.
For them we use the reductions of the actual walk traces themselves, so
that no comparison with an external table is needed. The sixth order has
its own fixed polynomial in the definition of `row`.
-/

noncomputable section
namespace Turns.CycleResidue
open Residue
open CycleFinite (rows)
open CycleRow (reduce T)

def needed : List ℕ := [4,8,10,12,14,18,24]

def shortRows (n : ℕ) : Poly := if n ∈ needed then rows n else reduce (T n)

theorem shortCertificates : Certificates shortRows :=
  CycleFinite.certificates_of_eq fun _ h => ite_eq_left h

theorem exclude_of_rows {q : ℚ} (hq : q ≠ 0)
    (hr : ∀ n ∈ needed, row rows n ^ rootExponent n =
      reduce (if n = 18 then dividedRow else T n)) : ¬ CyclicOver q := by
  apply exclude hq shortCertificates
  intro n hn
  by_cases h : n ∈ needed
  · have he : row shortRows n = row rows n := by simp [row,shortRows,h]
    rw [he]
    exact hr n h
  by_cases h6 : n = 6
  · subst n
    exact CycleRow.row_six _
  have hs : n = 16 ∨ n = 20 ∨ n = 22 := by
    simp [needed] at h
    unfold active at hn
    omega
  rw [row, ite_eq_right h6, shortRows, ite_eq_right h, ite_eq_right (show n ≠ 18 by omega),
      show rootExponent n = 1 from ite_eq_right (by omega), pow_one]

theorem row_eighteen : row rows 18 ^ rootExponent 18 = reduce dividedRow :=
  (CycleRow.ModNine.rows_of_orbit (CycleRow.rooted_nine CycleRow.polynomialLift
    CycleRow.polynomialLift_congruent MvPolynomial.X) dividedRow_spec).2

theorem exclude_of_two_rows {q : ℚ} (hq : q ≠ 0)
    (h10 : row rows 10 ^ rootExponent 10 = reduce (T 10))
    (h14 : row rows 14 ^ rootExponent 14 = reduce (T 14)) : ¬ CyclicOver q := by
  apply exclude_of_rows hq
  intro n hn
  simp only [needed, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CycleRow.Fast.check4
  · exact CycleRow.Fast.check8
  · exact h10
  · exact CycleRow.Fast.check12
  · exact h14
  · exact row_eighteen
  · exact CycleRow.Fast.check24

end Turns.CycleResidue
