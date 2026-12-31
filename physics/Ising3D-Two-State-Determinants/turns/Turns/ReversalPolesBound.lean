import Turns.ReversalPolesMarkStable
import Turns.ReversalStraightSubstituteCutoff

/-!
# A cutoff independent of the observed longitudinal order

For fixed parameter degree d the whole moment series is already
determined after the d + 1 logarithm window and 3(d + 1) geometric
window. Only the prior comparison with the first expansion uses
cutoffs that depend on the longitudinal coefficient.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open Filter
variable {K : Type*} [NormedField K] {P : Exp → ℕ → K} {x : Point K}
    {c : ℚ} {y : K} {a : Input x P c y}

theorem Stable.uniform_moments (h : Stable a) (b : Exp) {N t : ℕ}
    (hN : (∑ i, b i) < N) (ht : 3*N ≤ t) : MomentEq a b N t := by
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop N).and (h b)).exists
  obtain ⟨u, hu, hu'⟩ := ((eventually_ge_atTop (3*m)).and hm').exists
  intro j
  rw [Mark.Projection.row_moment_stable K hN (le_refl _) ht j,
      ← Mark.Projection.row_moment_stable K hN hm hu j]
  exact hu' j

end Turns.Reversal.Straight.Infinity

