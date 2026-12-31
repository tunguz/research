import Turns.ReversalFirstTable

/-! # The first exact integer identity in the shared table -/

noncomputable section
namespace Turns.Reversal.Shared
open MvPolynomial Matrix

theorem val_four {R : Type*} [CommRing R] (u x r b i : R) :
    val u x r b i 4 = 4*b^4 + 8*x^2*r^2 - 8*u*x*r^2 + 8*r^4 + 8*i^2 := by
  have hz : ((stdC r)^2).trace = 0 := by
    simp [stdC, pow_two, trace_fin_two]
    ring
  rw [val, ← std_coords, ← rooted_eq, rooted_four _ _ _ hz, std_coords]
  simp [fourth, point]
  ring

theorem table_four (θ D E r i : TableRing) : cleared θ D E r i 0 := by
  unfold cleared
  rw [show 2*0+4 = 4 by decide, val_four]
  norm_num [homEval, Ub.raw, Ub.p4, Ub.chunks, Ub.p4words, Ub.p4head, term, edeg]
  ring

theorem PolynomialTables.rest
    (h : ∀ k, 0 < k → k ≤ 16 → cleared (X 0) (X 1) (X 2) (X 3) (X 4) k) :
    PolynomialTables := by
  intro k hk
  by_cases hz : k = 0
  · subst k
    exact table_four _ _ _ _ _
  · exact h k (by omega) hk

end Turns.Reversal.Shared
