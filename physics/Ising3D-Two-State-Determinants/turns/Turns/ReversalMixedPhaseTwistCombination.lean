import Turns.ReversalMixedPhaseExplicitDiff
import Turns.ReversalMixedPhaseImplicit

/-!
# The first mixed numerator expanded at the unit pole

Clearing the thermal shift and the three potential pole factors before
expansion gives a polynomial of degree five in 1-y. At P = 2 its cubic
pole vanishes and its double pole has the stated principal coefficient.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase
variable {R : Type*} [CommRing R]

def s₀ (B P _Q : R) := -4*B^4*(P - 2)
def s₁ (B P Q : R) := 4*B^2*(4*B^2*P - 10*B^2 + B*Q + B - P + 2)
def s₂ (B P Q : R) :=
  -2*(12*B^4*P - 40*B^4 + 6*B^3*Q + 8*B^3 - 6*B^2*P + 18*B^2 - 2*B*Q - 2*B + 1)
def s₃ (B P Q : R) :=
  16*B^4*P - 80*B^4 + 12*B^3*Q + 24*B^3 - 12*B^2*P + 60*B^2 - 8*B*Q - 12*B + P
def s₄ (B P Q : R) :=
  -4*(B^4*P - 10*B^4 + B^3*Q + 4*B^3 - B^2*P + 11*B^2 - B*Q - 3*B - 1)
def s₅ (B _P _Q : R) := -2*(4*B^4 - 2*B^3 - 6*B^2 + 2*B + 1)

set_option maxHeartbeats 1000000 in
theorem combination (B P Q y : R) :
    y * Explicit.dr B P Q y * (1-y) + Explicit.da B P Q y * (1-y) +
      implicitNumerator B P 1 Q y =
      y*(s₀ B P Q + s₁ B P Q*(1-y) + s₂ B P Q*(1-y)^2 +
        (s₃ B P Q + s₄ B P Q*(1-y) + s₅ B P Q*(1-y)^2)*(1-y)^3) := by
  unfold Explicit.dr Explicit.da implicitNumerator slot c s₀ s₁ s₂ s₃ s₄ s₅
  ring

theorem s₀_two (B Q : R) : s₀ B 2 Q = 0 := by simp [s₀]

theorem s₁_two (B Q : R) : s₁ B 2 Q = -4*B^3*(2*B-1-Q) := by
  unfold s₁
  ring

end Turns.ReversalMixed.Phase
