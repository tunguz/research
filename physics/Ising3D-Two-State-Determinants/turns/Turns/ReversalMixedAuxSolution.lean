import Turns.ReversalMixedAuxSolutionFormal
import Turns.ReversalMixedAuxSolutionRead

/-!
# The actual auxiliary solution for the mixed pole

On the axis ρ=0, solve the scalar equation in a ring of polynomial-valued
series. At each perturbation order the projected logarithm is polynomial
in the thermal variable. The two grouped readings therefore vanish on
the same formal curve. Specialize that curve at a common small scale.

The nonzero E hypothesis is used only to divide out the leading factor
of E in both readings. No bound on the relative orders of E and ℓ is used.
-/

noncomputable section
namespace Turns.ReversalMixed.Implicit
open Reversal.Poles
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem axisSolution (h₃ : ‖(3:K)‖ < 1) (E l x z : integers K)
    (hE : residue E = 0) (hl : residue l = 0)
    (_hx : residue x = 0) (_hz : residue z = 0) (hE' : E ≠ 0) :
    ∃ y : integers K, residue y = 0 ∧ AxisSolution (Match.readings K h₃) E l x y z := by
  obtain ⟨χ,e,b,hχ,h₁,h₂,he,_⟩ := scaleAxis E l hE hl
  obtain ⟨Y,hY,hr⟩ := axis_formal x z e b
  rw [h₁,h₂]
  exact axisOfRegular h₃ χ e b x z hχ (he hE') Y hY hr

end Turns.ReversalMixed.Implicit
