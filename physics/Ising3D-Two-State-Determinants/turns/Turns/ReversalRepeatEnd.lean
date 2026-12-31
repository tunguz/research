import Turns.ReversalRepeatTables
import Turns.ReversalRepeatFinite
import Turns.ReversalPolesMidpoint
import Turns.ReversalTriple

/-!
# End of the repeated-root reduction

The finite two-chart checks, trace and norm identities, and infinite
order estimates are all applied here to the same actual matrix triple.
No expansion on either of the two subsequent charts is needed.
-/
namespace Turns.Reversal.Poles
open Walk

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [IsAlgClosed K] {Q : ℚ} {s : K} {A B D : Mat K} {p : Pt (integers K)}

theorem RepeatInput.toScaled (h : RepeatInput Q s A B D)
    (h₃ : ‖(3:K)‖ < 1) (hq : Q ≠ 0) : Nonempty (RepeatScaled Q K) :=
  h.second_scale h₃ hq (repeated_finite h₃)

/-- The new chart has strict gain and a genuinely nonzero higher coordinate.
The exact equality of the repeated eigenvalues is encoded by `x.diff` and
`x.det`. -/
theorem Normalized.repeat_reduction (h : Normalized Q s A B D p)
    (hs : ‖s‖ < 1) (hp : SecondCase p) (h₃ : ‖(3:K)‖ < 1) (hq : Q ≠ 0) :
    ∃ x : RepeatScaled Q K, x.D-x.M ≠ 0 ∨ x.E ≠ 0 ∨ x.G-x.ρ*x.M*x.B ≠ 0 := by
  obtain ⟨_,_,_,_,hi⟩ := h.repeatInput hs hp h₃
  obtain ⟨x⟩ := hi.toScaled h₃ hq
  exact ⟨x,x.pEq_ne hq⟩

end Turns.Reversal.Poles
