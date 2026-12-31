import Turns.Pressure22
import Turns.Pressure30
import Turns.ReversalPolesRows

/-!
# Pressure inputs for the primary ideal tests

The tests may omit the degree 26 and 28 equations if certificates
exist using only the other rows. The
degree 30 entry uses the default zero in the residue table, justified
by the quotient-cube calculation.
-/

noncomputable section
namespace Turns.Reversal.Poles

open MvPolynomial

def validRows (q : ℤ) : Set ℕ :=
  {n | n ∈ if q = 0 then [12,18,8,24,10,30,14,16,20,22]
                   else [4,12,18,8,24,10,30,14,16,20,22]}

def reducedRow (R : ℕ → Poly) (q : ℤ) (n : ℕ) : Poly :=
  eval₂Hom C (substitute q) (row R n) -
    C (Residue.target q n) * X 7 ^ (n / Residue.rootExponent n / 2)

def ReducedPrimary (R : ℕ → Poly) : Prop :=
  ∀ q ∈ ([-8,2,4,5,7,8,0] : List ℤ), target q ∈ Ideal.span (reducedRow R q '' validRows q)

theorem rhs_valid (q : ℤ) {n : ℕ} (hn : n ∈ validRows q) :
    rhs q n = Residue.target q n := by
  by_cases hq : q = 0
  · subst q
    rw [rhs_zero, Residue.zero_target]
  have hz : Pressure.z n ≡ Residue.pressure n [ZMOD 3] := by
    have he : n ≤ 24 ∨ n = 30 := by
      simp only [validRows, Set.mem_ofPred_eq, ite_eq_right hq, List.mem_cons, List.not_mem_nil,
        or_false] at hn
      omega
    rcases he with h | rfl
    · exact Pressure.z_table_le_twenty_four_mod_three n h
    · exact Pressure.z_thirty
  unfold rhs Residue.target
  split
  · rfl
  · exact (ZMod.intCast_eq_intCast_iff _ _ 3).mpr (hz.mul_left q)

theorem validRows_order (q : ℤ) {n : ℕ} (hn : n ∈ validRows q) :
    ∃ j : Fin 13, order j = n ∧ ¬(q = 0 ∧ order j = 4) := by
  by_cases hq : q = 0
  · simp only [validRows, Set.mem_ofPred_eq, ite_eq_left hq] at hn
    simp only [hq, true_and]
    revert n
    decide +kernel
  · simp only [validRows, Set.mem_ofPred_eq, ite_eq_right hq] at hn
    simp only [hq, false_and, not_false_eq_true, and_true]
    revert n
    decide +kernel

theorem reducedRow_mem (R : ℕ → Poly) (q : ℤ) {n : ℕ} (hn : n ∈ validRows q) :
    reducedRow R q n ∈ Set.range (generator R q) := by
  obtain ⟨j, rfl, h⟩ := validRows_order q hn
  exact ⟨j, by rw [generator, ite_eq_right h, rhs_valid q hn, reducedRow]⟩

theorem ReducedPrimary.primary {R : ℕ → Poly} (h : ReducedPrimary R) : Primary R := by
  intro q hq
  refine Ideal.span_mono ?_ (h q hq)
  rintro _ ⟨n, hn, rfl⟩
  exact reducedRow_mem R q hn

end Turns.Reversal.Poles
