import Turns.ReversalStraightFirstFace
import Turns.ReversalStraightGrowthLogFinish
import Turns.ReversalStraightSubstituteFinal
import Turns.ReversalStraightFluxPhysical

/-!
# Assembling the two straight projection identities

Each projection is a statement about coefficients before any
specialization to a valued field point. No divided row comparison,
assumption on the scale of the match, or initial-form equation is
required here.
-/

namespace Turns.Reversal.Straight.Taylor
open Infinity Poles

variable {K : Type*} [NormedField K] [CharZero K]

/-- Both the degree at infinity and the signed Euler derivative
are obtained from the same stabilized finite expressions. -/
theorem of_stable (h : Jet.Stable (F K)) (hs : SecondProjection K) : Identities K :=
  ⟨First.Face.pattern K, h.growth, h.signs, hs⟩

/-- The only two operations needed in addition to the stabilized
first-scale expansion are transfer to the second scale and reading
its marked coefficients. -/
theorem of_transfer (h : Jet.Stable (F K))
    (pass : ∀ {v : Point K} {P : Exp → ℕ → K} {Q : ℚ} {y : K} (a : Input v P Q y),
      Jet.Stable a.F → Infinity.Stable a)
    (test : ∀ {v : Point K} {P : Exp → ℕ → K} {Q : ℚ} {y : K} (a : Input v P Q y),
      Infinity.Stable a → ∃ l : LogRows a, ∀ u : Point K, RawFaces (a:=a) u l) :
    Identities K := by
  apply of_stable h
  intro v P Q y a he
  exact test a (pass a (by rw [he]; exact h))

/-- The first window is now instantiated by the tensor construction,
and the second by its differentiated marked resonances. The transfer
argument has no dependence on the pressure match or on pole vanishing. -/
theorem of_second
    (pass : ∀ {v : Point K} {P : Exp → ℕ → K} {Q : ℚ} {y : K} (a : Input v P Q y),
      Jet.Stable a.F → Infinity.Stable a) : Identities K :=
  of_transfer (Jet.stable_F K) pass (fun _ h => h.faces)

end Turns.Reversal.Straight.Taylor
