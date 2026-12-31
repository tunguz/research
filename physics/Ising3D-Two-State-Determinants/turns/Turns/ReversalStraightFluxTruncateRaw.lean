import Turns.ReversalStraightFluxTruncate
import Turns.ReversalStraightFluxGround
import Turns.ReversalStraightFluxVanish
import Turns.ReversalStraightFluxDegree

/-!
# Independence from the determinant normalization

For a requested Taylor coefficient, one fixed cutoff controls all
logarithm tails. The depth of the geometric factors can then grow
independently. This order of quantifiers avoids any uniformity assumption
on the projected factorization.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Filter

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem frontCoeff_raw (m n : ℕ) (d : Exp)
    (h : ∀ N : ℕ, ∀ᶠ L in atTop,
      frontCoeff m d n (partialLog N (adjusted K m L * ground K m)) =
      frontCoeff m d n (partialLog N (raw K m L))) :
    ∀ᶠ L in atTop, frontCoeff m d n (logarithm K m L) =
      frontCoeff m d n (partialLog L (raw K m L)) := by
  let N : ℕ := 5 * (∑ j, d j) + 2 * d 5 + n + 1
  have cmp : ∀ {f g : Ring K}, Tall m N (f-g) → frontCoeff m d n f = frontCoeff m d n g := by
    intro f g herr
    rw [← sub_eq_zero, ← frontCoeff_sub]
    exact frontCoeff_tall m n d _ (herr.mono (by unfold N; push_cast; omega))
  refine ((h N).and (eventually_ge_atTop N)).mono fun L hL => ?_
  have ha := Tall.adjusted (K := K) m L
  have hg := Tall.ground (K := K) m
  have hr := Tall.raw (K := K) m L
  have hmul := cmp (Tall.partialLog_mul m N ha hg)
  rw [frontCoeff_add, frontCoeff_ground, add_zero] at hmul
  rw [logarithm_eq_partialLog, ← cmp (Tall.partialLog_sub m N L ha hL.2),
    ← hmul, hL.1, cmp (Tall.partialLog_sub m N L hr hL.2)]

end Turns.Reversal.Straight.Infinity.Jet
