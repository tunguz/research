import Turns.CycleResidueLast
import Turns.CycleRowCheck14

/-!
# Exclusion of the nontriangular cyclic branch

The off-diagonal product of the turning matrix must be nonzero.
The scalar multiplier and both diagonal matrices are unrestricted.
The finite cutoff here is existential.

## Proof map

* `CyclicDescent.descent` preserves both the nonzero multiplier and the
  nonzero coupling. `CycleScale.normalized` embeds into the completed
  algebraic closure at three and uses a common scale for all entries.
* `finite_match` applies the valuation split to actual trace equations.
  `shortCertificates` uses seven polynomial rows plus the explicit
  substitution at degree six. `row_eighteen` uses rotation orbits of
  order nine, a coefficientwise divisibility check modulo nine, and
  cancellation of three in the integral polynomial ring. The fourteenth
  row uses triangular interpolation over a polynomial domain.
* `straight_of_finite` eliminates the exceptional reduction by comparing
  the multiplicative norms. `StraightUnit.cyclic` rules out a unit scale.
  With two unit straight entries, `CycleBoth.model_zero_of_pole` uses
  the bounded rational resolvent at every ideal precision to force
  the fourth moment to vanish.
* Thus `pole` leaves precisely one active straight entry, which
  `CycleScale.first_active` normalizes. `Precision.one_active` discharges
  this case from the scaled identities in every positive degree.
  Pointing and rooting the traces removes the length and axis factors.
  `Precision.project_uniform` bounds the entire Laurent tail using
  a single finite set of summands at each precision. Together with
  Taylor coefficient decay, `Precision.project_words` gives zero sums
  at all negative degrees. `Leading.TraceWord.principal` uses degrees
  −2, −3 and −9. The resulting equations force the product of the
  off-diagonal entries to vanish, contradicting the preserved coupling.
-/
namespace Turns.CycleResidue
open Walk
open Permutation (D)

theorem exclusion {q : ℚ} (hq : q ≠ 0) : ¬ CyclicOver q :=
  exclude_of_fourteen hq CycleRow.Fast.check14

theorem no_complex (μ : ℂ) : ¬ CyclicCase μ := by
  rintro ⟨p,hp,hm⟩
  obtain ⟨q,hq,_,h⟩ := CyclicDescent.descent hp hm
  exact exclusion hq h

theorem no_cyclic {A C : Mat ℂ} (hA : A.IsDiag) (hC : C.IsDiag)
    {M : Mat ℂ} (hn : M 0 1 * M 1 0 ≠ 0) (μ : ℂ) :
    ¬ IsingIdentity μ (rule A C (cyclicTurns M (D * M * D))) :=
  fun h => no_complex μ (CyclicDescent.symmetric A C M hA hC hn h)

theorem finite :
    ∃ N : ℕ, ∀ (A C M : Mat ℂ), A.IsDiag → C.IsDiag → M 0 1 * M 1 0 ≠ 0 →
      ∀ μ : ℂ, ¬ Through N μ (rule A C (cyclicTurns M (D * M * D))) := by
  obtain ⟨N,_,hN⟩ := Rational.finite_jet
  exact ⟨N, fun _ _ _ hA hC hn μ ht => no_cyclic hA hC hn μ (hN _ _ ht).1⟩

end Turns.CycleResidue
